import Antipode3
import Stop3

/-! The difference in first moments requires no lattice asymptotic at the origin. -/
noncomputable section
namespace Meeting.Three
open Real Filter Topology

theorem gap_rate {n : ℕ} (hn : 1 < n) :
    |gap n - 2 * Real.log 2 / π| ≤ Four.boundC / Real.log n + 2 * antiC / Real.sqrt n := by
  letI : NeZero (2*n) := ⟨by omega⟩
  obtain ⟨a,b⟩ := abs_le.mp (gap_bound hn)
  obtain ⟨c,d⟩ := abs_le.mp (antipode_bound hn)
  rw [abs_le]
  simp only [div_eq_mul_inv] at a b c d ⊢
  constructor <;> linarith only [a,b,c,d]

theorem gap_log_rate {n : ℕ} (hn : 1 < n) :
    |gap n - 2 * Real.log 2 / π| ≤ (Four.boundC + 4*antiC) / Real.log n := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hc : 0 < antiC := by unfold antiC; positivity
  refine (gap_rate hn).trans ?_
  rw [add_div, add_le_add_iff_left]
  apply (div_le_div_iff₀ (by positivity) (Real.log_pos hn')).mpr
  have h : Real.log n ≤ 2 * Real.sqrt n := by
    have ha := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos h0)
    rw [Real.log_sqrt h0.le] at ha
    linarith only [ha]
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

theorem gap_limit : Tendsto gap atTop (𝓝 (2*Real.log 2/π)) := by
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (h.const_div_atTop (Four.boundC + 4*antiC))
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact gap_log_rate hn

#print axioms gap_rate
#print axioms gap_log_rate
#print axioms gap_limit
end Meeting.Three
