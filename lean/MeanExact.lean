import Mean4

/-!
# Closed form of the half-period contribution

A finite cosine series evaluates the half-period row. We use only the
finite geometric recurrence and orthogonality, with no infinite series.
-/

noncomputable section
namespace Meeting.Four
open Finset
open scoped Real
variable {L : ℕ} [NeZero L]

private def rowAngle (j : Fin L) : ℝ := 2 * (π * (j.val : ℝ) / (L : ℝ))

private def rowPoly (q : ℝ) (j : Fin L) : ℝ :=
  ∑ k : Fin L, q ^ k.val * Real.cos ((k.val : ℝ) * rowAngle j)

private lemma rowPoly_total (q : ℝ) : ∑ j : Fin L, rowPoly q j = (L : ℝ) := by
  have h (k j : Fin L) : Real.cos ((k.val : ℝ) * rowAngle j) = (char1 k j).re := by
    rw [char1_exp, Complex.exp_ofReal_mul_I_re, rowAngle]
    congr 1
    ring
  have modes (k : Fin L) :
      ∑ j : Fin L, Real.cos ((k.val : ℝ) * rowAngle j) = if k = 0 then (L : ℝ) else 0 := by
    simp only [h, ← Complex.re_sum, sum_char1]
    split <;> simp
  unfold rowPoly
  rw [sum_comm]
  simp [← mul_sum, modes, mul_ite]

private lemma rowPoly_eval (q : ℝ) (j : Fin L) :
    (1 - 2 * q * Real.cos (rowAngle j) + q^2) * rowPoly q j =
      (1 - q^L) * (1 - q * Real.cos (rowAngle j)) := by
  let t := rowAngle j
  let f (k : ℕ) := q^k * (Real.cos (k * t) - q * Real.cos (k * t - t))
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have ht : (L : ℝ) * t = (j.val : ℝ) * (2 * π) := by
    unfold t rowAngle
    field_simp
    ring
  have step (k : ℕ) :
      (1 - 2 * q * Real.cos t + q^2) * (q^k * Real.cos (k * t)) =
        f k - f (k + 1) := by
    unfold f
    rw [Nat.cast_add, Nat.cast_one, add_mul (k : ℝ), one_mul, add_sub_cancel_right, pow_succ,
      Real.cos_add, Real.cos_sub]
    ring
  have hend : f 0 - f L = (1 - q^L) * (1 - q * Real.cos t) := by
    simp [f, ht, Real.cos_nat_mul_two_pi, Real.cos_nat_mul_two_pi_sub]
    ring
  unfold rowPoly
  rw [Fin.sum_univ_eq_sum_range (fun k => q^k * Real.cos (k * rowAngle j)),
    mul_sum, sum_congr rfl (fun k _ => step k), sum_range_sub']
  exact hend

/-- The geometric ratio in the exact mean. -/
def meanQ : ℝ := 3 - 2 * Real.sqrt 2

theorem meanQ_bounds : 0 < meanQ ∧ meanQ < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h' := Real.sqrt_nonneg 2
  unfold meanQ
  constructor <;> nlinarith

private lemma rowPoly_term (j : Fin L) :
    (1 - meanQ^L) * Real.sqrt 2 * (1 / (1 + Real.sin (π * (j.val : ℝ) / (L : ℝ))^2)) =
      2 * rowPoly meanQ j - (1 - meanQ^L) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have alg : 1 - meanQ^2 = 4 * meanQ * Real.sqrt 2 := by unfold meanQ; nlinarith
  have gap : 4 * meanQ * (1 + Real.sin (π * (j.val : ℝ) / (L : ℝ))^2) =
      1 - 2 * meanQ * Real.cos (rowAngle j) + meanQ^2 := by
    have e : 1 + meanQ^2 = 6 * meanQ := by unfold meanQ; nlinarith
    rw [Real.sin_sq_eq_half_sub, rowAngle]
    linarith only [e]
  rw [← mul_div_assoc, mul_one, div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (show 4 * meanQ ≠ 0 from mul_ne_zero (by norm_num) meanQ_bounds.1.ne')
  calc
    _ = (1 - meanQ^L) * (1 - meanQ^2) := by rw [alg]; ring
    _ = (2 * rowPoly meanQ j - (1 - meanQ^L)) *
        (1 - 2 * meanQ * Real.cos (rowAngle j) + meanQ^2) := by
      linarith only [rowPoly_eval meanQ j]
    _ = _ := by rw [← gap]; ring

/-- Closed form of the surviving half-period row, for every positive size. -/
theorem meanB_exact (L : ℕ) [NeZero L] :
    meanB L = (L : ℝ) / Real.sqrt 2 * (1 + meanQ^L) / (1 - meanQ^L) := by
  have hq : 0 < 1 - meanQ^L :=
    sub_pos.mpr (pow_lt_one₀ meanQ_bounds.1.le meanQ_bounds.2 (NeZero.ne L))
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have h : (1 - meanQ^L) * Real.sqrt 2 * meanB L = L * (1 + meanQ^L) := by
    rw [meanB, mul_sum, sum_congr rfl (fun j _ => rowPoly_term j),
      sum_sub_distrib, ← mul_sum, rowPoly_total, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [eq_div_iff hq.ne', div_mul_eq_mul_div, eq_div_iff hs.ne']
  linarith only [h]

/-- Exact mean, with the order `L⁻¹` and `L⁻²` corrections displayed. -/
theorem ht_mean_exact {n : ℕ} (hL : L = 2*n) :
    (∑ x : Grid L, ht x) / (L : ℝ)^2 =
      2/3 + Real.sqrt 2 / (L : ℝ) * ((1 + meanQ^L) / (1 - meanQ^L)) +
        1 / (3 * (L : ℝ)^2) := by
  have hne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hq : 0 < 1 - meanQ^L :=
    sub_pos.mpr (pow_lt_one₀ meanQ_bounds.1.le meanQ_bounds.2 (NeZero.ne L))
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  rw [ht_mean hL, meanB_exact]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

#print axioms ht_mean_exact
#print axioms meanQ_bounds
#print axioms meanB_exact

end Meeting.Four
