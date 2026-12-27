import Stationary
import Torus
import Scales

/-!
# Combining first-hit density and trace averaging for the lifted walk

State n contains exactly the same-color ordered pairs. The definitions
below construct the density inputs used by the averaging theorem for the
two different starts. The common analytical inputs are listed below.
-/
noncomputable section
namespace Meeting.Torus
open ReflectedWalks.Images ReflectedWalks.UniformHits ReflectedWalks.Parity
variable {n : ℕ}

def sites (n : ℕ) : ℕ := (2*n)^2
def unitMass (n : ℕ) : ℝ := 1 / (sites n : ℝ)

theorem scaling (hn : 0 < n) : (sites n : ℝ) * unitMass n = 1 := by
  have ht : 0 < sites n := by unfold sites; positivity
  rw [unitMass, mul_one_div, div_self (by positivity)]

theorem graph_mass (hn : 0 < n) (i : Sign) (z : Point n) :
    uniform (graph i z) = 2*(unitMass n)^2 := by
  have he : 2 * (starts n).length = (sites n)^2 := by
    rw [starts_size, sites, ← pow_mul]
  have ht : 0 < sites n := by unfold sites; positivity
  have hp : 0 < (starts n).length := by
    have : 0 < sites n ^ 2 := by positivity
    omega
  have e : 2 * ((starts n).length:ℝ) = (sites n:ℝ)^2 := by exact_mod_cast he
  unfold uniform unitMass
  field_simp
  nlinarith

theorem graph_range (i : Sign) (x : State n) :
    x ∈ Set.range (graph i) ↔ graph i (firstSite x) = x := by
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · exact fun h => ⟨_, h⟩

variable (o : Occupation (transition (n := n)) uniform touch)

theorem reference_density (z : Point n) :
    marginal o.w firstSite z ≤ 4 * unitMass n := by
  have sym (i : Sign) (a b : Point n) :
      ∃ e : State n ≃ State n, e (graph i a) = graph i b ∧
        (∀ x, uniform (e x) = uniform x) ∧
        (∀ x y, transition (e x) (e y) = transition x y) ∧
        (∀ x, e x ∈ Set.range (graph i) ↔ x ∈ Set.range (graph i)) := by
    obtain ⟨e, h₁, h₂, h₃, h₄⟩ := transitive i a b
    exact ⟨e, h₁, h₂, h₃, fun x => by rw [graph_range, graph_range, h₄]⟩
  have est := o.stationary_marginal firstSite graph (fun _ _ => rfl) cover sym z
  simpa only [unitMass, mul_one_div, sites, Point, Fintype.card_prod,
    Fintype.card_fin, sq] using est

def reference : Hit (State n) (Point n) :=
  ⟨o.w, firstSite, unitMass n, 4, o.pos, o.mass, by unfold unitMass; positivity,
    by norm_num, reference_density o⟩

variable {start : State n → ℝ} (c : Occupation transition start touch)

structure Scenario (n : ℕ) where
  size : 1 < n
  start : State n → ℝ
  base : Occupation (transition (n := n)) uniform touch
  chain : Occupation transition start touch
  χ : State n → ℝ
  C : ℝ
  δ : ℝ
  K : ℝ
  positive : 0 < δ
  Kpos : 0 ≤ K
  mix : Mixing transition uniform χ (sites n) C (Real.exp (-(δ / (sites n:ℝ))))
  kind : (start = uniform ∧ Invariant transition (uniform (n := n))) ∨
    ∃ x : State n, start = (fun y => if y = x then 1 else 0) ∧
      ∀ t < sites n, ∀ i a, |kernel transition t x (graph i a)| ≤ K * (unitMass n)^2

namespace Scenario
variable (q : Scenario n)

def D := 4*q.K + 4*(2+q.C)

theorem density (z : Point n) :
    marginal q.chain.w firstSite z ≤ q.D * unitMass n := by
  rcases q.kind with ⟨eq, _⟩ | ⟨x, eq, he⟩
  · have same (t : ℕ) : q.chain.a t = q.base.a t := by
      induction t with
      | zero => rw [q.chain.zero, q.base.zero, eq]
      | succ t ih =>
        funext y
        rw [q.chain.step, q.base.step, ih]
    have hw : q.chain.w = q.base.w := by
      funext y
      simp only [Occupation.w, same]
    rw [hw]
    have d : 4 ≤ q.D := by unfold D; linarith [q.Kpos, q.mix.C_nonneg]
    exact (reference_density q.base z).trans
      (mul_le_mul_of_nonneg_right d (by unfold unitMass; positivity))
  · exact q.chain.corner_marginal q.base firstSite graph (fun y => (cover y).mp)
      x (congrFun eq) (scaling (by have := q.size; omega)) he q.mix
      (reference_density q.base) z

def law : Hit (State n) (Point n) :=
  ⟨q.chain.w, firstSite, unitMass n, q.D, q.chain.pos, q.chain.mass,
   by unfold unitMass; positivity, by unfold D; linarith [q.Kpos, q.mix.C_nonneg], q.density⟩

/-- The remaining representation assumptions identify the ordinary restarted
walk probabilities and the centering convention. -/
structure Representation (m : Window q.law) : Prop where
  time : m.T = sites n
  shift : m.shift = translate
  factor : ∀ t < m.T, ∀ x i z,
    kernel transition t x (graph i (m.shift (firstSite x) z)) = m.p t z * m.q t i x z
  center : ∑ a, m.g a = 0

variable {q} {m : Window q.law} (rep : q.Representation m)

def model : System m where
  P := transition
  start := q.start
  hit := touch
  dec := inferInstance
  occ := q.chain
  law := rfl
  d := graph
  diag := fun i z => (cover _).mpr ⟨i, rfl⟩
  perm := by
    rw [rep.shift]
    exact fun v => ⟨fun _ _ h => translate_cancel h, translate_onto v⟩
  factor := rep.factor
  μ := uniform
  χ := q.χ
  C := q.C
  δ := q.δ
  positive := q.positive
  scale := by rw [rep.time]; exact scaling (by have := q.size; omega)
  uniform := graph_mass (by have := q.size; omega)
  mix := by rw [rep.time]; exact q.mix
  centered := rep.center

theorem startBound : (model rep).StartBound q.K := by
  rcases q.kind with hs | ⟨x, hp, hx⟩
  · exact Or.inl hs
  · refine Or.inr ⟨x, hp, ?_⟩
    intro t ht
    rw [rep.time] at ht
    exact hx t ht

/-- The conclusion involves the first-hit law derived from arrivals of
the actual 16-attempt walk. The analytic assumptions are explicit. -/
theorem trace_rate (G : ℕ → ℕ → ℝ) (p : ℕ → ℕ → ℕ → ℝ)
    (N c η A M k : ℝ)
    (walk : m.TwoStep (fun x => x.val.2) G p N c (Real.exp (-(η / (m.T:ℝ)))))
    (hc0 : 0 ≤ c) (hη : 0 < η) (ha : (m.T:ℝ)*c ≤ A)
    (hc : ∀ a, m.g a = trace G a - unitMass n * ∑ z : Point n, trace G z)
    (hm : unitMass n * ∑ a : Point n, (trace G a)^2 ≤ M)
    (hk : 0 < k) (growth : k * Real.log n ≤ G 0 0) :
    |avg q.chain.w (fun x => trace G (firstSite x)) -
      unitMass n * ∑ a : Point n, trace G a| ≤
      (model rep).budget (1+M) q.K (4*(A*(1+η⁻¹))) (2*M) / (k * Real.log n) := by
  have meet (x : State n) (hx : touch x) :
      project (firstSite x) = project x.val.2 := of_decide_eq_true hx
  exact (model rep).uniform_rate _ G p N c η A M q.K k walk hc0 hη ha meet
    q.Kpos (startBound rep) rep.time hc hm q.size hk growth

end Scenario

#print axioms graph_mass
#print axioms reference_density
#print axioms Scenario.density
#print axioms Scenario.model
#print axioms Scenario.trace_rate

end Meeting.Torus
