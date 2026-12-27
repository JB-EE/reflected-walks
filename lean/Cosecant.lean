import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite cosecant-square sum used in Section 4

A real-variable proof with finite sums. After removing the zero Fourier mode,
the sum weighted by `1 - cos (2 * a * x)` has constant second difference
`-4`. We solve this recurrence and sum in `a` to remove the weight.
-/

noncomputable section
namespace Meeting.Four
open Finset
open scoped Real

variable {L : ℕ}

private def halfAngle (L j : ℕ) : ℝ := π * j / L

private lemma sin_halfAngle_ne {j : ℕ} (hj : 0 < j) (hjL : j < L) :
    Real.sin (halfAngle L j) ≠ 0 := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (hj.trans hjL)
  apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
  · unfold halfAngle
    positivity
  · exact (div_lt_iff₀ hL).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hjL) Real.pi_pos)

/-- Orthogonality of the nonconstant cosine modes by telescoping sines. -/
private lemma cos_range_zero {a : ℕ} (ha : 0 < a) (haL : a < L) :
    (∑ j ∈ range L, Real.cos (2 * (j : ℝ) * halfAngle L a)) = 0 := by
  let x := halfAngle L a
  let f (j : ℕ) := Real.sin (2 * (j : ℝ) * x - x)
  have hx : Real.sin x ≠ 0 := sin_halfAngle_ne ha haL
  have hL : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr (ha.trans haL)).ne'
  have hend : f L = f 0 := by
    have h : 2 * (L : ℝ) * x = (a : ℝ) * (2 * π) := by
      unfold x halfAngle
      field_simp
      ring
    simp [f, h, Real.sin_nat_mul_two_pi_sub]
  apply mul_left_cancel₀ (show 2 * Real.sin x ≠ 0 from mul_ne_zero two_ne_zero hx)
  rw [mul_zero, mul_sum]
  calc
    _ = ∑ j ∈ range L, (f (j+1) - f j) := by
      apply sum_congr rfl
      intro j _
      change 2 * Real.sin x * Real.cos (2 * (j : ℝ) * x) = _
      unfold f
      rw [Nat.cast_add, Nat.cast_one,
        show 2 * ((j : ℝ) + 1) * x - x = 2 * j * x + x by ring,
        Real.sin_add, Real.sin_sub]
      ring
    _ = 0 := by rw [sum_range_sub, hend, sub_self]

private def modeKernel (x : ℝ) (a : ℕ) : ℝ :=
  (1 - Real.cos (2 * (a : ℝ) * x)) / Real.sin x ^ 2

private lemma cos_double (x : ℝ) : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq x]

private lemma modeKernel_one {x : ℝ} (hx : Real.sin x ≠ 0) :
    modeKernel x 1 = 2 := by
  unfold modeKernel
  rw [Nat.cast_one, mul_one, cos_double, div_eq_iff (pow_ne_zero 2 hx)]
  ring

private lemma modeKernel_diff {x : ℝ} (hx : Real.sin x ≠ 0) (a : ℕ) :
    modeKernel x (a+2) + modeKernel x a - 2 * modeKernel x (a+1) =
      4 * Real.cos (2 * ((a+1 : ℕ) : ℝ) * x) := by
  let t := 2 * ((a+1 : ℕ) : ℝ) * x
  have hp : 2 * ((a+2 : ℕ) : ℝ) * x = t + 2 * x := by
    unfold t
    push_cast
    ring
  have hm : 2 * (a : ℝ) * x = t - 2 * x := by
    unfold t
    push_cast
    ring
  unfold modeKernel
  rw [hp, hm, Real.cos_add, Real.cos_sub, cos_double x]
  unfold t
  field_simp
  ring

private def modeSum (L a : ℕ) : ℝ :=
  ∑ j ∈ range L, modeKernel (halfAngle L j) a

private lemma modeSum_one (hL : 0 < L) : modeSum L 1 = 2 * ((L : ℝ) - 1) := by
  calc
    _ = ∑ j ∈ range L, ((2 : ℝ) - if j = 0 then 2 else 0) := by
      apply sum_congr rfl
      intro j hj
      by_cases hj0 : j = 0
      · simp [hj0, modeKernel, halfAngle]
      · rw [if_neg hj0, sub_zero]
        exact modeKernel_one (sin_halfAngle_ne (Nat.pos_of_ne_zero hj0) (mem_range.mp hj))
    _ = _ := by
      rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_range.mpr hL), sum_const, card_range,
        nsmul_eq_mul]
      ring

private lemma modeSum_diff {a : ℕ} (ha : a+1 < L) :
    modeSum L (a+2) + modeSum L a - 2 * modeSum L (a+1) = -4 := by
  have hL : 0 < L := (Nat.succ_pos a).trans ha
  unfold modeSum
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ j ∈ range L, (4 * Real.cos (2 * (j : ℝ) * halfAngle L (a+1)) -
        if j = 0 then 4 else 0) := by
      apply sum_congr rfl
      intro j hj
      by_cases hj0 : j = 0
      · simp [hj0, modeKernel, halfAngle]
      · rw [if_neg hj0, sub_zero,
          modeKernel_diff (sin_halfAngle_ne (Nat.pos_of_ne_zero hj0) (mem_range.mp hj))]
        unfold halfAngle
        ring_nf
    _ = _ := by
      rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_range.mpr hL), ← mul_sum,
        cos_range_zero (Nat.succ_pos a) ha, mul_zero, zero_sub]

private lemma modeSum_eval {a : ℕ} (ha : a ≤ L) :
    modeSum L a = 2 * (a : ℝ) * ((L : ℝ) - a) := by
  induction a using Nat.twoStepInduction with
  | zero => simp [modeSum, modeKernel]
  | one => simpa using modeSum_one ha
  | more a ih ih' =>
    have h := modeSum_diff (show a+1 < L by omega)
    rw [ih (by omega), ih' (by omega)] at h
    push_cast at h ⊢
    linarith

private lemma modeSum_total (L : ℕ) :
    (∑ a ∈ range L, modeSum L a) = (L : ℝ) * (((L : ℝ)^2 - 1) / 3) := by
  let f (k : ℕ) := (k : ℝ) * ((k : ℝ) - 1) * (3 * (L : ℝ) - 2 * k + 1) / 3
  calc
    _ = ∑ a ∈ range L, (f (a+1) - f a) := by
      apply sum_congr rfl
      intro a ha
      rw [modeSum_eval (mem_range.mp ha).le]
      unfold f
      push_cast
      ring
    _ = _ := by
      rw [sum_range_sub]
      unfold f
      push_cast
      ring

private lemma modeKernel_total {j : ℕ} (hj : j < L) :
    (∑ a ∈ range L, modeKernel (halfAngle L j) a) =
      (L : ℝ) * (1 / Real.sin (halfAngle L j) ^ 2) := by
  by_cases hj0 : j = 0
  · simp [hj0, modeKernel, halfAngle]
  · unfold modeKernel
    rw [← sum_div, sum_sub_distrib, cos_range_zero (Nat.pos_of_ne_zero hj0) hj,
      sum_const, card_range, nsmul_eq_mul]
    ring

/-- Exact finite cosecant-square identity. The summand at `j = 0` is zero
by the convention for division in a field in Lean. -/
theorem csc_sum {L : ℕ} [NeZero L] :
    (∑ j : Fin L, 1 / Real.sin (π * (j.val : ℝ) / (L : ℝ)) ^ 2) =
      ((L : ℝ)^2 - 1) / 3 := by
  apply mul_left_cancel₀ (show (L : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne L))
  rw [Fin.sum_univ_eq_sum_range (fun j => 1 / Real.sin (π * (j : ℝ) / (L : ℝ)) ^ 2) L,
    mul_sum, ← modeSum_total]
  unfold modeSum
  rw [sum_comm]
  exact sum_congr rfl fun _ hj => (modeKernel_total (mem_range.mp hj)).symm

#print axioms csc_sum
end Meeting.Four
