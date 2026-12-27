import ScalarRatio

/-!
# Logarithm of the principal geometric factor

The Taylor remainder and the error from taking the integer part of the time
are bounded separately. Each costs at most a fixed multiple of 1/D.
-/

noncomputable section
namespace Meeting.Seven
open Real Filter

variable {c : ℝ}

private theorem log_error {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/2) :
    |Real.log (1-y) + y| ≤ 2*y^2 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |y| < 1 by rw [abs_of_pos hy]; linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_of_pos hy,
    Nat.reduceAdd] at h
  rw [add_comm (Real.log _)]
  apply h.trans
  apply (div_le_iff₀ (show 0 < 1-y by linarith)).mpr
  linarith only [mul_le_mul_of_nonneg_left hy' (sq_nonneg y)]

/-- Integer rounding adds at most 1/D to the error in the log power. -/
theorem floor_log_error {x u D : ℝ} (hd : 2 ≤ D)
    (hx : 0 ≤ x) (hx' : x ≤ 2*u*D) :
    |(⌊x⌋₊:ℝ) * Real.log (1-1/D) - (-(x/D))| ≤ (4*u+1)/D := by
  have hp : 0 < D := by linarith
  have hy : 1/D ≤ 1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  have hf := Nat.floor_le hx
  have hq := (div_le_iff₀ hp).mpr (hf.trans hx')
  rw [add_div]
  apply (abs_sub_le _ (-((⌊x⌋₊:ℝ)/D)) _).trans
  apply add_le_add
  · rw [sub_neg_eq_add, show (⌊x⌋₊:ℝ)/D = (⌊x⌋₊:ℝ)*(1/D) by ring, ← mul_add,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (⌊x⌋₊:ℝ) * (2*(1/D)^2) :=
        mul_le_mul_of_nonneg_left (log_error (by positivity) hy) (Nat.cast_nonneg _)
      _ = 2*((⌊x⌋₊:ℝ)/D)/D := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hq]) hp.le
  · rw [neg_sub_neg, ← sub_div, abs_div, abs_of_pos hp, abs_of_nonneg (sub_nonneg.mpr hf)]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith only [Nat.lt_floor_add_one x]

/-- Expansion of the entire log power, including the floor in the time. -/
theorem log_power_rate {D : ℕ → ℝ}
    (hD : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |D n / (n:ℝ)^2 - (Real.log n / π + c)| ≤ C / Real.log n)
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |(⌊u * (n:ℝ)^2 * Real.log n / π⌋₊:ℝ) * Real.log (1 - 1 / D n) -
        (-u + π * c * u / Real.log n)| ≤ C / (Real.log n)^2 := by
  let x (n : ℕ) := u * (n:ℝ)^2 * Real.log n / π
  have hB := denominator_bounds hD
  have hq : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |-(x n / D n) - (-u + π * c * u / Real.log n)| ≤ C / (Real.log n)^2 := by
    apply quotient_rate (F := fun n => -(x n / D n)) hD
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hB, log_eventually_ge 1, eventually_gt_atTop 0] with n hd hl hn
    have hp : 0 < D n := by linarith only [hd.2.2.2]
    have h : -(x n / D n) * (D n / (n:ℝ)^2) = -u * (Real.log n / π + c) +
        π * c * u / π := by
      unfold x
      field_simp [hp.ne', Real.pi_ne_zero]
      ring
    rw [h, sub_self, abs_zero]
    exact div_nonneg zero_le_one (by linarith)
  obtain ⟨C,hC,h⟩ := hq
  refine ⟨4*u+1+C, by positivity, ?_⟩
  filter_upwards [hB, h, log_eventually_ge 1, eventually_gt_atTop 0] with n hd hn hl hn0
  have hl' : 0 < Real.log n := by linarith
  have hx : x n ≤ 2*u*D n := by
    have ho := (le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp
      (show Real.log n / π / 2 ≤ D n / (n:ℝ)^2 by linarith only [hd.2.1])
    unfold x
    simp only [div_eq_mul_inv] at ho ⊢
    linarith only [mul_le_mul_of_nonneg_left ho hu.le]
  rw [add_div]
  apply (abs_sub_le _ (-(x n / D n)) _).trans
  refine add_le_add ?_ hn
  apply (floor_log_error hd.2.2.2 (by unfold x; positivity) hx).trans
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd.2.2.1

#print axioms floor_log_error
#print axioms log_power_rate
end Meeting.Seven
