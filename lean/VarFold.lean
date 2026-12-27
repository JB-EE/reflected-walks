import VarPerron

/-!
# Exact spectral transfer to the reflected grid

The matrix on the original grid counts ordered direction attempts and
deletes contact rows and columns. The fiber indicator for each live state
intertwines the two kernels by the one-tick folding identity.
-/

noncomputable section
namespace Meeting.Six
open Finset ReflectedWalks.Images ReflectedWalks.UniformHits
open ReflectedWalks.Projection ReflectedWalks.Parity Meeting.Torus Meeting.Four
variable {n : ℕ}

/-- Distinct ordered pairs on the original grid with equal checkerboard color. -/
abbrev GridLive (n : ℕ) := {p : Site × Site //
  inGrid n p.1 ∧ inGrid n p.2 ∧ p.1 ≠ p.2 ∧ color p.1 = color p.2}

private def gridIndex (p : GridLive n) :
    (Fin (n+1) × Fin (n+1)) × (Fin (n+1) × Fin (n+1)) :=
  ((⟨p.val.1.1, Nat.lt_succ_of_le p.property.1.1⟩,
    ⟨p.val.1.2, Nat.lt_succ_of_le p.property.1.2⟩),
   (⟨p.val.2.1, Nat.lt_succ_of_le p.property.2.1.1⟩,
    ⟨p.val.2.2, Nat.lt_succ_of_le p.property.2.1.2⟩))

instance gridLiveFinite (n : ℕ) : Fintype (GridLive n) :=
  Fintype.ofInjective gridIndex (by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun z => ((z.1.1.val, z.1.2.val), (z.2.1.val, z.2.2.val))) h)

def gridTarget (p : GridLive n) (a b : Site) : ℕ :=
  if (a,b) = p.val then 1 else 0

/-- Matrix entry of the live reflected walk. Both attempted inward directions
count independently when a coordinate is at a boundary. -/
def gridQ (p q : GridLive n) : ℝ :=
  (tick (bounce n) (gridTarget q) p.val.1 p.val.2 : ℝ) / 16

theorem gridQ_nonneg (p q : GridLive n) : 0 ≤ gridQ p q := by
  unfold gridQ
  positivity

namespace Folding

def viewPair (x : State n) : Site × Site := (project x.val.1, project x.val.2)

theorem hit_iff (x : State n) : touch x ↔ (viewPair x).1 = (viewPair x).2 :=
  decide_eq_true_iff

def index (x : State n) (hx : ¬touch x) : GridLive n :=
  ⟨viewPair x, project_inGrid _, project_inGrid _, mt (hit_iff x).mpr hx, by
    rw [viewPair, project_color, project_color]
    exact parity_eq x⟩

theorem onto (hn : 0 < n) (p : GridLive n) : ∃ x : State n, viewPair x = p.val := by
  obtain ⟨a,ha⟩ := project_onto hn p.val.1 p.property.1
  obtain ⟨b,hb⟩ := project_onto hn p.val.2 p.property.2.1
  have hx : (a,b) ∈ starts n := by
    rw [starts_mem, sameColor, decide_eq_true_eq]
    rw [← project_color, ← project_color, ha, hb]
    exact p.property.2.2.2
  exact ⟨⟨(a,b),hx⟩, Prod.ext ha hb⟩

def fiber (p : GridLive n) (x : State n) : ℝ :=
  gridTarget p (project x.val.1) (project x.val.2)

theorem fiber_eq (p : GridLive n) (x : State n) :
    fiber p x = if viewPair x = p.val then 1 else 0 := by
  simp [fiber, gridTarget, viewPair]

theorem fiber_hit (p : GridLive n) (x : State n) (hx : touch x) :
    fiber p x = 0 := by
  have he := (hit_iff x).mp hx
  rw [fiber_eq, if_neg]
  intro h
  rw [h] at he
  exact p.property.2.2.1 he

theorem fiber_step (x : State n) (hx : ¬ touch x) (p : GridLive n) :
    act Q (fiber p) x = gridQ (index x hx) p := by
  have he : act Q (fiber p) x = act transition (fiber p) x := by
    refine sum_congr rfl fun y _ => ?_
    rw [Q, if_neg hx]
    by_cases hy : touch y
    · rw [fiber_hit _ _ hy, mul_zero, mul_zero]
    · rw [if_neg hy]
  rw [he, act_step, gridQ]
  change _ = (tick (bounce n) (gridTarget p) (project x.val.1) (project x.val.2) : ℝ) / 16
  rw [← fold_tick]
  simp only [fiber, tick, sum4, Nat.cast_add, dirs, pairs, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.sum_cons,
    List.sum_nil, stepState, move, add_zero, add_assoc]

def pull (g : GridLive n → ℝ) (x : State n) := ∑ p, fiber p x * g p

theorem pull_hit (g : GridLive n → ℝ) (x : State n) (hx : touch x) : pull g x = 0 := by
  simp only [pull, fiber_hit _ _ hx, zero_mul, sum_const_zero]

theorem pull_eq (g : GridLive n → ℝ) (x : State n) (p : GridLive n)
    (hx : viewPair x = p.val) : pull g x = g p := by
  simp [pull, fiber_eq, hx, ← Subtype.ext_iff]

theorem intertwine (g : GridLive n → ℝ) (x : State n) :
    act Q (pull g) x = pull (act gridQ g) x := by
  by_cases hx : touch x
  · rw [pull_hit _ x hx]
    simp [act,Q,hx]
  rw [pull_eq _ x (index x hx) rfl]
  calc
    _ = ∑ p, act Q (fiber p) x * g p := by
      simp only [act, pull, mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ = _ := by simp only [fiber_step x hx]; rfl

theorem pull_pos {g : GridLive n → ℝ} (hg : ∀ p, 0 ≤ g p) (x : State n) :
    0 ≤ pull g x := by
  by_cases hx : touch x
  · rw [pull_hit _ _ hx]
  · rw [pull_eq _ _ (index x hx) rfl]
    exact hg _

theorem upper (hn : 0 < n) {r : ℝ} (hr : IsRadius (Q (n := n)) r)
    (a : ℝ) (f : GridLive n → ℝ) (hf : ∀ p, 0 ≤ f p) (hne : ∃ p, f p ≠ 0)
    (he : ∀ p, a * f p ≤ act gridQ f p) : a ≤ r := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨x,hx⟩ := onto hn p
  refine hr.bound _ (pull f) (pull_pos hf) ⟨x, by rwa [pull_eq _ _ _ hx]⟩ ?_
  intro y
  rw [intertwine]
  by_cases hy : touch y
  · rw [pull_hit _ _ hy, pull_hit _ _ hy, mul_zero]
  · rw [pull_eq _ _ (index y hy) rfl, pull_eq _ _ (index y hy) rfl]
    exact he _

def mass (p : GridLive n) := ∑ x, fiber p x

def push (w : State n → ℝ) (p : GridLive n) := avg (fiber p) w / mass p

theorem fiber_nonneg (p : GridLive n) (x : State n) : 0 ≤ fiber p x := by
  rw [fiber_eq]
  split <;> norm_num

theorem mass_pos (hn : 0 < n) (p : GridLive n) : 0 < mass p := by
  obtain ⟨x,hx⟩ := onto hn p
  exact sum_pos' (fun y _ => fiber_nonneg p y)
    ⟨x, mem_univ _, by rw [fiber_eq, if_pos hx]; norm_num⟩

theorem fiber_pull (p : GridLive n) (g : GridLive n → ℝ) :
    avg (fiber p) (pull g) = mass p * g p := by
  rw [avg, mass, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : viewPair x = p.val
  · rw [pull_eq g x p hx]
  · rw [fiber_eq, if_neg hx, zero_mul, zero_mul]

theorem fiber_push (hn : 0 < n) (p : GridLive n) (w : State n → ℝ) :
    avg (fiber p) (pull (push w)) = avg (fiber p) w := by
  rw [fiber_pull, push, mul_div_cancel₀ _ (mass_pos hn p).ne']

theorem pull_push (hn : 0 < n) (g : GridLive n → ℝ) (w : State n → ℝ) :
    avg (pull g) (pull (push w)) = avg (pull g) w := by
  have h (v : State n → ℝ) : avg (pull g) v = ∑ p, g p * avg (fiber p) v := by
    simp only [avg, pull, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun x _ => by ring
  simp only [h, fiber_push hn]

/-- Symmetry of the lifted chain allows each eigenvector to be averaged over
fibers. Weighting by the number of representatives gives a right eigenvector. -/
theorem push_eigen (hn : 0 < n) {r : ℝ} {w : State n → ℝ}
    (he : ∀ x, act Q w x = r * w x) (p : GridLive n) :
    act gridQ (push w) p = r * push w p := by
  let δ := fun q : GridLive n => if q = p then (1:ℝ) else 0
  have hd : pull δ = fiber p := by
    funext x
    simp [pull, δ, mul_ite]
  have hstep : act Q (fiber p) = pull (act gridQ δ) := by
    rw [← hd]
    exact funext (intertwine δ)
  have hswap (f g : State n → ℝ) : avg f (act Q g) = avg (act Q f) g := by
    rw [avg, Q_swap, avg]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  apply mul_left_cancel₀ (mass_pos hn p).ne'
  calc
    _ = avg (fiber p) (pull (act gridQ (push w))) := (fiber_pull _ _).symm
    _ = avg (fiber p) (act Q (pull (push w))) := by rw [funext (intertwine (push w))]
    _ = avg (fiber p) (act Q w) := by
      rw [hswap, hswap (fiber p) w, hstep, pull_push hn]
    _ = r * avg (fiber p) w := by
      rw [avg, avg, mul_sum]
      exact sum_congr rfl fun x _ => by rw [he, mul_left_comm]
    _ = _ := by rw [← fiber_push hn p w, fiber_pull, mul_left_comm]

end Folding
#print axioms gridQ_nonneg
#print axioms Folding.onto
#print axioms Folding.fiber_step
#print axioms Folding.intertwine
#print axioms Folding.upper
#print axioms Folding.push_eigen
end Meeting.Six
