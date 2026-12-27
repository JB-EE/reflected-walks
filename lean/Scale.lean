import WalkRec
import Scalar
import ScalarLeading

/-!
# Scales for the survival recurrence

Use the unconditional logarithmic leading term and the limit of the gap
between the two means to check the finite-time hypotheses.
-/
noncomputable section
namespace Meeting.Six
open Meeting.Three Meeting.Seven Real Filter

def clock (u : ℝ) (n : ℕ) := ⌊u * (n:ℝ)^2 * Real.log n / π⌋₊

theorem m_div {n : ℕ} (hn : 0 < n) : M0 n / (n:ℝ)^2 = stationaryMean n := by
  rw [M0, mul_div_cancel_right₀ _ (by positivity)]

theorem e_div {n : ℕ} (hn : 0 < n) : E0 n / (n:ℝ)^2 = cornerMean n := by
  rw [E0, mul_div_cancel_right₀ _ (by positivity)]

theorem gap_bounded : ∀ᶠ n : ℕ in atTop, |gap n| ≤ 1000 := by
  have h0 : 0 < 2 * Real.log 2 / π :=
    div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) Real.pi_pos
  have h1 : 2 * Real.log 2 / π < 1000 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith only [Real.two_le_pi, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  filter_upwards [gap_limit.eventually_const_lt h0, gap_limit.eventually_lt_const h1] with n h k
  exact (abs_of_pos h).le.trans k.le

theorem scale : ∀ᶠ n : ℕ in atTop, V n ≤ M0 n ∧ M0 n ≤ (V n)^2 ∧
    |E0 n - M0 n| ≤ V n ∧ (n:ℝ)^2 * Real.log n ≤ 10*M0 n := by
  have hlo : 1/10 < 1/π := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_le_four]
  have hhi : 1/π < 1 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith only [Real.two_le_pi]
  filter_upwards [stationary_ratio.eventually_const_lt hlo, stationary_ratio.eventually_lt_const hhi,
    gap_bounded, log_eventually_ge 10000, eventually_ge_atTop 1] with n h k hg hl hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl' : 0 < Real.log n := by linarith
  have hm := (lt_div_iff₀ hl').mp h
  have hs := (div_lt_iff₀ hl').mp k
  have hn' : Real.log n ≤ (n:ℝ)^2 := by
    nlinarith only [hn1, Real.log_le_sub_one_of_pos hn0]
  unfold M0 E0 V
  refine ⟨mul_le_mul_of_nonneg_right (by linarith only [hm, hl]) (sq_nonneg _), ?_, ?_, ?_⟩
  · have hm' : stationaryMean n ≤ (n:ℝ)^2 := by linarith only [hs, hn']
    linarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg (n:ℝ)), sq_nonneg ((n:ℝ)^2)]
  · rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (n:ℝ)), ← gap_eq]
    exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)
  · linarith only [mul_le_mul_of_nonneg_right hm.le (sq_nonneg (n:ℝ))]

theorem small_V : ∀ᶠ n : ℕ in atTop, 0 < M0 n ∧ V n/M0 n ≤ 10000/Real.log n := by
  filter_upwards [scale, log_eventually_ge 1, eventually_gt_atTop 0] with n h hl hn
  have hp := (vp hn).trans_le h.1
  refine ⟨hp, (div_le_div_iff₀ hp (by linarith : 0 < Real.log n)).mpr ?_⟩
  unfold V
  linarith only [h.2.2.2]

#print axioms m_div
#print axioms e_div
#print axioms gap_bounded
#print axioms scale
#print axioms small_V
end Meeting.Six
