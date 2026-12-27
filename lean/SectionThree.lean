import Gap3
import Published3
import Fold3

/-!
# First moments
The gap in Gap3 and the logarithmic leading term here are unconditional.
Only the two absolute constant terms below use the displayed trace hypothesis.
-/
noncomputable section
namespace Meeting.Three
open Real Filter Topology Meeting.Four

def stationaryMean (n : ℕ) : ℝ :=
  if hn : 0 < n then mean (stationaryLaw hn) / (n:ℝ)^2 else 0

def cornerMean (n : ℕ) : ℝ :=
  if hn : 0 < n then mean (cornersLaw hn) / (n:ℝ)^2 else 0

theorem gap_eq (n : ℕ) : gap n = cornerMean n - stationaryMean n := by
  unfold gap cornerMean stationaryMean
  split <;> simp [sub_div]

theorem trace_error {n : ℕ} [NeZero (2*n)] :
    |traceAverage n - 2/3| ≤ 3 / side n := by
  simp only [traceAverage, trace_ht, scale_avg]
  have h := ht_mean_error (L := 2*n) (n := n) rfl
  simpa [side] using h

theorem stationary_offset {n : ℕ} [NeZero (2*n)] (hn : 1 < n) :
    |stationaryMean n - (green n 0 0 + 2/3)/2| ≤
      (boundC / Real.log n + 3 / side n)/2 := by
  have hp : 0 < n := by omega
  have ht : stationaryMean n =
      (green n 0 0 + firstAverage (stationaryLaw hp).w)/2 := by
    rw [stationaryMean, dif_pos hp, mean_stationary]
    field_simp
    ring
  rw [ht, abs_le]
  obtain ⟨a,b⟩ := abs_le.mp (first_meeting hn).1
  obtain ⟨c,d⟩ := abs_le.mp (trace_error (n := n))
  constructor <;> linarith only [a,b,c,d]

theorem corner_offset {n : ℕ} [NeZero (2*n)] (hn : 1 < n) :
    |cornerMean n - ((green n 0 0 + 2/3)/2 + 2 * Real.log 2/π)| ≤
      (boundC / Real.log n + 3 / side n)/2 + 2 * antiC / Real.sqrt n := by
  have hp : 0 < n := by omega
  have ht : cornerMean n =
      (green n 0 0 + firstAverage (cornersLaw hp).w - 4*green n n n)/2 := by
    rw [cornerMean, dif_pos hp, mean_corners]
    field_simp
    ring
  rw [ht, abs_le]
  obtain ⟨a,b⟩ := abs_le.mp (first_meeting hn).2
  obtain ⟨c,d⟩ := abs_le.mp (trace_error (n := n))
  obtain ⟨e,f⟩ := abs_le.mp (antipode_bound hn)
  simp only [div_eq_mul_inv] at a b c d e f ⊢
  constructor <;> linarith only [a,b,c,d,e,f]

def leadingC := (originC + 2/3 + boundC / Real.log 2 + 3)/2

theorem stationary_leading {n : ℕ} (hn : 1 < n) :
    |stationaryMean n - Real.log n/π| ≤ leadingC := by
  letI : NeZero (2*n) := ⟨by omega⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < n := by omega
  obtain ⟨a,b⟩ := abs_le.mp (stationary_offset hn)
  obtain ⟨c,d⟩ := abs_le.mp (origin_leading hp)
  have e := div_le_div_of_nonneg_left boundC_pos.le
    (Real.log_pos (by norm_num : (1:ℝ) < 2)) (Real.log_le_log (by norm_num) hn')
  have f : 3 / side n ≤ 3 := by
    rw [div_le_iff₀ (side_pos hp)]
    unfold side
    linarith
  rw [abs_le, leadingC]
  simp only [div_eq_mul_inv] at a b c d e f ⊢
  constructor <;> linarith only [a,b,c,d,e,f]

theorem stationary_ratio :
    Tendsto (fun n : ℕ => stationaryMean n / Real.log n) atTop (𝓝 (1/π)) := by
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (h.const_div_atTop leadingC)
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  rw [Real.norm_eq_abs, show stationaryMean n / Real.log n - 1 / π =
      (stationaryMean n - Real.log n/π) / Real.log n by
        rw [sub_div, div_right_comm (Real.log n) π, div_self hp.ne'],
    abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (stationary_leading hn) hp.le

theorem corner_ratio :
    Tendsto (fun n : ℕ => cornerMean n / Real.log n) atTop (𝓝 (1/π)) := by
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' := (gap_limit.div_atTop h).add stationary_ratio
  simpa only [zero_add, gap_eq, ← add_div, sub_add_cancel] using h'

def errorTerm (n : ℕ) (B : ℝ) :=
  ((B+1/2)/side n^2 + boundC / Real.log n + 3/side n)/2

theorem sharp_means {n : ℕ} (hn : 1 < n) {B : ℝ}
    (ey : |squareTrace n - side n^2 * latticeMain n| ≤ B) :
    |stationaryMean n - (Real.log n/π + cR)| ≤ errorTerm n B ∧
    |cornerMean n - (Real.log n/π + cR + 2 * Real.log 2 / π)| ≤
      errorTerm n B + 2 * antiC / Real.sqrt n := by
  letI : NeZero (2*n) := ⟨by omega⟩
  have hp : 0 < n := by omega
  obtain ⟨a,b⟩ := abs_le.mp (origin_sharp hp ey)
  obtain ⟨c,d⟩ := abs_le.mp (stationary_offset hn)
  obtain ⟨e,f⟩ := abs_le.mp (corner_offset hn)
  rw [← lattice_constant hp, errorTerm, abs_le, abs_le]
  exact ⟨⟨by linarith only [a,c], by linarith only [b,d]⟩,
    ⟨by linarith only [a,e], by linarith only [b,f]⟩⟩

#print axioms gap_eq
#print axioms trace_error
#print axioms stationary_offset
#print axioms corner_offset
#print axioms stationary_leading
#print axioms stationary_ratio
#print axioms corner_ratio
#print axioms sharp_means

/-- The only external estimate in the sharp means. It is a proposition,
not a postulate. In the source, the square side is L = 2n. -/
def squareEstimate : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, |squareTrace n - side n^2 * latticeMain n| ≤ B

theorem conditional_rate (ey : squareEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |stationaryMean n - (Real.log n/π + cR)| ≤ C/Real.log n ∧
      |cornerMean n - (Real.log n/π + cR + 2 * Real.log 2 / π)| ≤ C/Real.log n := by
  obtain ⟨B,hB,h⟩ := ey
  have hc : 0 < antiC := by unfold antiC; positivity
  have hb := boundC_pos
  refine ⟨((B+1/2) + boundC + 3)/2 + 4*antiC, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 1] with n he hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hl := Real.log_pos hn'
  have hle := Real.log_le_sub_one_of_pos h0
  have h1 := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ B+1/2) hl
    (show Real.log n ≤ side n^2 by unfold side; nlinarith)
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) hl
    (show Real.log n ≤ side n by unfold side; linarith)
  have h3 : 2 * antiC / Real.sqrt n ≤ 4 * antiC / Real.log n := by
    apply (div_le_div_iff₀ (by positivity) hl).mpr
    have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos h0)
    rw [Real.log_sqrt h0.le] at h4
    linarith only [mul_le_mul_of_nonneg_left h4 hc.le,hc]
  obtain ⟨a,b⟩ := sharp_means hn he
  refine ⟨a.trans ?_,b.trans ?_⟩
  · have h4 : 0 ≤ 4*antiC / Real.log n := by positivity
    unfold errorTerm
    simp only [div_eq_mul_inv] at h1 h2 h4 ⊢
    linarith only [h1,h2,h4]
  · unfold errorTerm
    simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
    linarith only [h1,h2,h3]

#print axioms conditional_rate
end Meeting.Three

#check Meeting.Three.stop_point
#check Meeting.Three.mean_first_moment
#check Meeting.Three.mean_corners_folded
#check Meeting.Three.antipode_bound
#check Meeting.Three.stationary_ratio
#check Meeting.Three.corner_ratio
#check Meeting.Three.gap_limit
#check Meeting.Three.conditional_rate
