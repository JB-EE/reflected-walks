import Concrete

/-!
# The lifted transition is the product of two ordinary walks

Work with the actual 16-attempt transition from Section 5, retaining repeated
directions even on the smallest torus.  The recursive kernel `single` sums
the four cardinal directions, starting with the time-zero indicator.
-/
noncomputable section
namespace Meeting.Torus
open ReflectedWalks.Images ReflectedWalks.Projection ReflectedWalks.UniformHits
open ReflectedWalks.Parity
variable {n : ℕ}

def single : ℕ → Point n → Point n → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t+1, x, y => (single t (torusStep x .west) y + single t (torusStep x .east) y +
      single t (torusStep x .south) y + single t (torusStep x .north) y) / 4

theorem step_parity (a : Point n) (d : Dir) :
    parity (torusStep a d) = 1 - parity a := by
  cases d <;> simp only [parity, torusStep, prev, nextCoord] <;> split <;> omega

theorem parity_eq (x : State n) : parity x.val.1 = parity x.val.2 :=
  of_decide_eq_true ((starts_mem _).mp x.property)

def stepState (d : Move) (x : State n) : State n :=
  ⟨move d x.val, by
    rw [starts_mem, sameColor, decide_eq_true_eq]
    change parity (torusStep x.val.1 d.1) = parity (torusStep x.val.2 d.2)
    rw [step_parity, step_parity, parity_eq x]⟩

private theorem attempt_sum (x : State n) (f : State n → ℝ) (ds : List Move) :
    (∑ y : State n, ((ds.filter fun d => decide (move d x.val = y.val)).length : ℝ) *
      f y) = (ds.map fun d => f (stepState d x)).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have eq (y : State n) :
        (((d :: ds).filter fun e => decide (move e x.val = y.val)).length : ℝ) * f y =
          (if stepState d x = y then f y else 0) +
          ((ds.filter fun e => decide (move e x.val = y.val)).length : ℝ) * f y := by
      have hh : stepState d x = y ↔ move d x.val = y.val := Subtype.ext_iff
      simp only [List.filter_cons, decide_eq_true_eq, hh]
      split <;> simp
      ring
    simp only [eq, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem act_step (x : State n) (f : State n → ℝ) :
    act transition f x =
      ((pairs dirs dirs).map fun d => f (stepState d x)).sum / 16 := by
  rw [← attempt_sum, Finset.sum_div, act]
  exact Finset.sum_congr rfl fun y _ => by unfold transition; ring

theorem kernel_product (t : ℕ) (x y : State n) :
    kernel transition t x y =
      single t x.val.1 y.val.1 * single t x.val.2 y.val.2 := by
  induction t generalizing x with
  | zero =>
    have h : x = y ↔ x.val.1 = y.val.1 ∧ x.val.2 = y.val.2 := by
      rw [Subtype.ext_iff, Prod.ext_iff]
    by_cases he : x.val.1 = y.val.1 <;> simp [kernel, iter, single, h, he]
  | succ t ih =>
    change act transition (fun z => kernel transition t z y) x = _
    rw [act_step]
    simp only [ih, dirs, pairs, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
      stepState, move, single]
    ring

#print axioms stepState
#print axioms act_step
#print axioms kernel_product

end Meeting.Torus
