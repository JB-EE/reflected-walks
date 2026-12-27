import Scalar

/-!
# Leading exponential profile

Only bounded errors in the two scaled means are needed for the joint limit.
In particular no constant term in the square trace is used here.
-/
noncomputable section
namespace Meeting.Seven
open Real Filter

private theorem leading_div {x d L C : ℝ} (hL : 0 < L) (hd : L/π ≤ 2*d)
    (hx : |x*d| ≤ C) : |x| ≤ 2*π*C / L := by
  have hp : 0 < d := by linarith only [div_pos hL Real.pi_pos, hd]
  rw [abs_mul, abs_of_pos hp] at hx
  rw [le_div_iff₀ hL]
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ Real.pi_pos).mp hd) (abs_nonneg x),
    mul_le_mul_of_nonneg_left hx Real.pi_pos.le]

private theorem leading_exp {x u L K : ℝ} (hL : 0 < L) (hk : K ≤ L)
    (h : |x - (-u)| ≤ K/L) :
    |Real.exp x - Real.exp (-u)| ≤ Real.exp (-u) * 2 * K/L := by
  have he := Real.abs_exp_sub_one_le (h.trans ((div_le_one hL).mpr hk))
  rw [show Real.exp x - Real.exp (-u) = Real.exp (-u) * (Real.exp (x - (-u)) - 1) by
        rw [mul_sub, ← Real.exp_add, mul_one, add_sub_cancel],
      abs_mul, abs_of_pos (Real.exp_pos (-u)), mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left h (by norm_num))) (Real.exp_pos _).le

/-- Quantitative exponential limit from the common leading order of D and E. -/
theorem leading_power {D E : ℕ → ℝ} {u : ℝ} (hu : 0 < u)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |D n / (n:ℝ)^2 - Real.log n/π| ≤ C ∧
      |E n / (n:ℝ)^2 - D n / (n:ℝ)^2| ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |E n / D n * (1 - 1 / D n)^⌊u * (n:ℝ)^2 * Real.log n / π⌋₊ -
        Real.exp (-u)| ≤ C / Real.log n := by
  obtain ⟨C,hC,hc⟩ := h
  let K := 4*u+1+2*π*(u*C)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨2*π*C + Real.exp (-u)*2*K, by positivity, ?_⟩
  filter_upwards [hc, log_eventually_ge K, log_eventually_ge ((4+2*C)*π),
    eventually_ge_atTop 1] with n hn hL hl hn1
  set L := Real.log n
  set d := D n / (n:ℝ)^2
  let x := u * (n:ℝ)^2 * L / π
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  have hl' : 0 < L := hK.trans_le hL
  have hlarge := (le_div_iff₀ Real.pi_pos).mpr hl
  have hd : L/π ≤ 2*d := by linarith only [hlarge, (abs_le.mp hn.1).1]
  have hd' : 2 ≤ d := by linarith only [hd, hlarge, hC]
  have hdn := (le_div_iff₀ (show 0 < (n:ℝ)^2 by positivity)).mp hd'
  have hm : 2 ≤ D n := by nlinarith only [hdn, hn']
  have hp : 0 < D n := by linarith
  have hld : L ≤ D n := by nlinarith only [hdn, hn', Real.log_le_sub_one_of_pos hn0]
  have ha : |E n / D n - 1| ≤ 2*π*C/L := by
    apply leading_div hl' hd
    rw [show (E n / D n - 1)*d = E n / (n:ℝ)^2 - d by
      unfold d
      field_simp [hp.ne']]
    exact hn.2
  have hx : x ≤ 2*u*D n := by
    have ho := (le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp
      (show L / π / 2 ≤ D n / (n:ℝ)^2 by linarith only [hd])
    unfold x
    simp only [div_eq_mul_inv] at ho ⊢
    linarith only [mul_le_mul_of_nonneg_left ho hu.le]
  have ht : |-(x / D n) - (-u)| ≤ 2*π*(u*C)/L := by
    apply leading_div hl' hd
    rw [show (-(x / D n) - (-u))*d = u*(d - L/π) by
          unfold d x
          field_simp [hp.ne', Real.pi_ne_zero]
          ring,
        abs_mul, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left hn.1 hu.le
  have hb : |(⌊x⌋₊:ℝ) * Real.log (1 - 1/D n) - (-u)| ≤ K/L := by
    unfold K
    rw [add_div]
    apply (abs_sub_le _ (-(x / D n)) _).trans
    refine add_le_add ?_ ht
    apply (floor_log_error hm (by unfold x; positivity) hx).trans
    exact div_le_div_of_nonneg_left (by positivity) hl' hld
  have hy : 0 < 1 - 1 / D n := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have he := leading_exp hl' hL hb
  rw [Real.exp_nat_mul, Real.exp_log hy] at he
  have hpow : |(1 - 1 / D n)^⌊x⌋₊| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact pow_le_one₀ hy.le (sub_le_self _ (by positivity))
  rw [add_div]
  apply (abs_sub_le _ ((1 - 1 / D n)^⌊x⌋₊) _).trans
  refine add_le_add ?_ he
  change |E n / D n * (1 - 1 / D n)^⌊x⌋₊ - (1 - 1 / D n)^⌊x⌋₊| ≤ _
  rw [← sub_one_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hpow).trans ha

#print axioms leading_power
end Meeting.Seven
