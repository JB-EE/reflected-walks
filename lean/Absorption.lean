import Occupation
import Parity

/-! Finite expected absorption from periodic mixing.
Use a centered unit forcing with its compensating mass at one target.
A shifted Poisson potential is everywhere at least one and drops by
one per live step. This proof does not presume absorption. -/
noncomputable section
namespace Meeting.Four
open Finset ReflectedWalks.Parity
variable {X : Type} [Fintype X] [DecidableEq X]
  {P : X → X → ℝ} {μ χ : X → ℝ} {T : ℕ} {C r : ℝ}
  {hit : X → Prop} [DecidablePred hit]

omit [DecidablePred hit] in
theorem barrier (h : Mixing P μ χ T C r) (row : ∀ x, ∑ y, P x y = 1)
    (mass : ∑ y, μ y = 1) (d : X) (hd : hit d) (hp : 0 < μ d) :
    ∃ F : X → ℝ, (∀ x, 1 ≤ F x) ∧ (∀ x, ¬hit x → F x - act P F x = 1) := by
  let Y (x : X) : ℝ := 1 - if x = d then 1 / μ d else 0
  have cent : ∑ x, μ x * Y x = 0 := by
    simp only [Y, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib, mass,
      sum_ite_eq', mem_univ, if_true, mul_one_div, div_self hp.ne', sub_self]
  let U := potential P Y
  let B := 1 + ∑ x, |U x|
  refine ⟨fun x => U x + B, ?_, ?_⟩
  · intro x
    have hm : |U x| ≤ ∑ y, |U y| := single_le_sum (fun i _ => abs_nonneg (U i)) (mem_univ x)
    dsimp only [B]
    linarith [neg_le_abs (U x)]
  intro x hx
  have hu : U x - act P U x = 1 := by
    rw [show U = potential P Y from rfl, poisson _ _ (converges (h.mode cent))]
    simp [Y, show x ≠ d by rintro rfl; contradiction]
  have ha : act P (fun y => U y + B) x = act P U x + B := by
    simp only [act, mul_add, sum_add_distrib, ← sum_mul, row, one_mul]
  rw [ha]
  dsimp only
  linarith only [hu]

theorem absorption (h : Mixing P μ χ T C r) (pos : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) (mass : ∑ y, μ y = 1)
    (d : X) (hd : hit d) (hp : 0 < μ d) (start : X → ℝ) (hi : ∀ x, 0 ≤ start x) (z : X) :
    Summable (fun t => arrivals P start hit t z) := by
  obtain ⟨F, hF, drift⟩ := barrier h row mass d hd hp
  let a := arrivals P start hit
  have ha (t : ℕ) (x : X) : 0 ≤ a t x := by
    induction t generalizing x with
    | zero => exact hi x
    | succ t ih =>
      rw [show a (t+1) = arrivals P start hit (t+1) from rfl, arrivals]
      refine sum_nonneg fun y _ => mul_nonneg ?_ (pos _ _)
      split
      · exact le_rfl
      · exact ih y
  let R := fun t => ∑ x, a t x * F x
  have step (t : ℕ) : a t z ≤ R t - R (t+1) := by
    have ea : R (t+1) = ∑ x, (if hit x then 0 else a t x) * act P F x := by
      simp only [R, a, arrivals, act, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    rw [ea]
    refine (single_le_sum (s := univ) (fun x _ => ha t x) (mem_univ z)).trans ?_
    unfold R
    rw [← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    split
    next hx => rw [zero_mul, sub_zero]; exact le_mul_of_one_le_right (ha t x) (hF x)
    next hx => rw [← mul_sub, drift x hx, mul_one]
  apply summable_of_sum_range_le (c := R 0) (fun t => ha t z)
  intro m
  refine (sum_le_sum fun t _ => step t).trans ?_
  rw [sum_range_sub']
  exact sub_le_self _ (sum_nonneg fun x _ => mul_nonneg (ha m x) (zero_le_one.trans (hF x)))

#print axioms barrier
#print axioms absorption
end Meeting.Four
