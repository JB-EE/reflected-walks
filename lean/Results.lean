import Spectral
import Survival
import Regular
import OriginSeries
import PlaceProfile

/-!
# First meetings of two reflected walks

The three quantitative statements share one constant. Its existence,
the rates, and the joint limit do not require a lattice asymptotic.
The published trace theorem enters only in the last identification.
-/
noncomputable section
namespace Meeting.Result
open Meeting.Six Meeting.Three Meeting.Place Filter Real Topology

def MeanRates (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |stationaryMean n - (Real.log n/π+c)| ≤ C/Real.log n ∧
    |cornerMean n - (Real.log n/π+c+2*Real.log 2/π)| ≤ C/Real.log n

def Main (c : ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |normalizedD n - (Real.log n / π + c)| ≤ C / Real.log n ∧
    |cornerMean n - (Real.log n / π + c + 2 * Real.log 2 / π)| ≤ C / Real.log n) ∧
  (∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |Six.S n (clock u n) - Real.exp (-u) * (1 + (2 * Real.log 2 + π * c * u) / Real.log n)| ≤
      C / (Real.log n)^2)

def intercept : ℝ :=
  limUnder atTop (fun n : ℕ => stationaryMean n - Real.log n/π)

theorem at_intercept {c : ℝ} (h : MeanRates c) :
    Tendsto (fun n : ℕ => stationaryMean n - Real.log n/π) atTop (𝓝 c) := by
  obtain ⟨C,_,hc⟩ := h
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hl.const_div_atTop C)
  filter_upwards [hc] with n hn
  rw [Real.norm_eq_abs,sub_sub]
  exact hn.1

theorem mean_rates : MeanRates intercept := by
  obtain ⟨c,hc⟩ := series_means regular_limit
  rw [intercept,(at_intercept (c := c) hc).limUnder_eq]
  exact hc

theorem intercept_limit :
    Tendsto (fun n : ℕ => stationaryMean n - Real.log n/π) atTop (𝓝 intercept) :=
  at_intercept mean_rates

theorem main_of_means {c : ℝ} (h : MeanRates c) : Main c := by
  refine ⟨?_,fun _ hu => abstract_survival h hu⟩
  obtain ⟨A,ha,a⟩ := h
  obtain ⟨B,hb,b⟩ := radius_comparison
  refine ⟨B+A,by positivity,?_⟩
  filter_upwards [a,b,eventually_gt_atTop 1] with n h1 h2 hn
  rw [add_div]
  have hp := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  exact ⟨(abs_sub_le _ (stationaryMean n) _).trans (add_le_add h2 h1.1),
    h1.2.trans (le_add_of_nonneg_left (by positivity))⟩

/-- Theorem 1 with an intrinsically defined constant. -/
theorem intrinsic_main : Main intercept := main_of_means mean_rates

theorem joint_limit {u : ℝ} (hu : 0 ≤ u) {f : ℝ → ℝ → ℝ}
    (hf : Lip f) (hb : Bounded f) :
    Tendsto (testedTail u f) atTop (𝓝 (Real.exp (-u) * integral f)) :=
  joint_profile_limit hu hf hb

theorem gamma_identification (ey : squareEstimate) : intercept = cR :=
  tendsto_nhds_unique intercept_limit (at_intercept (conditional_rate ey))

/-- Theorem 1 with the paper's closed form, using exactly its cited input. -/
theorem named_main (ey : squareEstimate) : Main cR := by
  rw [← gamma_identification ey]
  exact intrinsic_main

#print axioms mean_rates
#print axioms intercept_limit
#print axioms intrinsic_main
#print axioms joint_limit
#print axioms gamma_identification
#print axioms named_main
end Meeting.Result
