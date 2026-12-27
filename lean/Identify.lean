import Results

/-! Separating the value of the constant from the rate of convergence.
Even identification along one unbounded subsequence is sufficient. -/
noncomputable section
namespace Meeting.Result
open Meeting.Six Meeting.Three Meeting.Four Filter Real Topology

def traceRemainder (n : ℕ) : ℝ := squareTrace n / side n ^ 2 - latticeMain n

theorem trace_limit :
    Tendsto traceRemainder atTop (𝓝 (2 * (intercept - cR))) := by
  let h := fun n : ℕ => traceRemainder n - 2*(stationaryMean n - Real.log n/π - cR)
  have hz : Tendsto h atTop (𝓝 0) := by
    have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ?_ (hl.const_div_atTop (boundC+4))
    filter_upwards [eventually_gt_atTop 1] with n hn
    letI : NeZero (2*n) := ⟨by omega⟩
    have hn0 : 0 < n := by omega
    have hn1 : (1:ℝ) < n := by exact_mod_cast hn
    have hl0 := Real.log_pos hn1
    have hle := Real.log_le_sub_one_of_pos (show (0:ℝ) < n by linarith)
    have h1 : 3 / side n ≤ 3 / Real.log n :=
      div_le_div_of_nonneg_left (by norm_num) hl0 (by unfold side; linarith)
    have h2 : 1/(2*side n^2) ≤ 1/Real.log n :=
      one_div_le_one_div_of_le hl0 (by unfold side; nlinarith)
    have hp : 0 ≤ 1/(2*side n^2) := by positivity
    have ho : green n 0 0 = squareTrace n / side n^2 - 1/(2*side n^2) := origin_exact hn0
    have hc := lattice_constant hn0
    obtain ⟨a,b⟩ := abs_le.mp (stationary_offset hn)
    have h3 : (boundC+4)/Real.log n = boundC/Real.log n + 3/Real.log n + 1/Real.log n := by ring
    change |traceRemainder n - 2*(stationaryMean n - Real.log n/π - cR)| ≤ _
    rw [traceRemainder,abs_le,h3]
    constructor <;> linarith only [a,b,h1,h2,hp,ho,hc]
  have h1 := hz.add ((intercept_limit.sub_const cR).const_mul 2)
  simpa only [h,sub_add_cancel, zero_add] using h1

theorem identified_on_subsequence {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (h : Tendsto (traceRemainder ∘ s) atTop (𝓝 0)) : intercept = cR := by
  have he := tendsto_nhds_unique (trace_limit.comp hs) h
  linarith

theorem main_on_subsequence {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (h : Tendsto (traceRemainder ∘ s) atTop (𝓝 0)) : Main cR := by
  rw [← identified_on_subsequence hs h]
  exact intrinsic_main

#print axioms trace_limit
#print axioms identified_on_subsequence
#print axioms main_on_subsequence
end Meeting.Result
