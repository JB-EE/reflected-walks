import PlaceFactor
import Scalar

/-!
# A quantitative factorization at the diffusive logarithmic scale

Only the leading stationary mean is used here. The error bound is
uniform over the bounded Lipschitz class and does not depend on the
second-order lattice estimate.
-/

noncomputable section
namespace Meeting.Six
open Filter Topology Meeting.Place Meeting.Three Meeting.Four Meeting.Torus Meeting.Seven
open scoped Real

theorem joint_factor_size :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, 0 < M hn ∧ V n/M hn ≤ (2000*π)/Real.log n := by
  have plt : 1/(2*π) < 1/π := one_div_lt_one_div_of_lt Real.pi_pos (by linarith [Real.pi_pos])
  have hlow := stationary_ratio.eventually (lt_mem_nhds plt)
  filter_upwards [hlow, eventually_gt_atTop 1] with n hmean hn'
  intro hn
  have h1 : (1:ℝ) < n := by exact_mod_cast hn'
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos h1
  have hmin : (n:ℝ)^2 * Real.log n < M hn * (2*π) := by
    change 1/(2*π) < stationaryMean n / Real.log n at hmean
    rw [stationaryMean, dif_pos hn, div_div, div_lt_div_iff₀ (by positivity) (by positivity),
      one_mul] at hmean
    exact hmean
  have hm : 0 < M hn := by
    apply pos_of_mul_pos_left (lt_trans (by positivity) hmin) (by positivity : 0 ≤ 2*π)
  refine ⟨hm, ?_⟩
  rw [div_le_div_iff₀ hm hl, V]
  linarith only [hmin]

theorem joint_factor_from_bounds {u A : ℝ} (hu : 0 < u) (hA : 0 < A)
    (hV : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, 0 < M hn ∧ V n/M hn ≤ A/Real.log n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ f : ℝ → ℝ → ℝ,
      Lip f → Bounded f →
      |jointAt hn f ⌊u * (n:ℝ)^2 * Real.log n / π⌋₊ -
        survival (cornersLaw hn) ⌊u * (n:ℝ)^2 * Real.log n / π⌋₊ * integral f| ≤
        C / Real.log n := by
  obtain ⟨K,hK,hk⟩ := block_rate hu
  have hc := placeC_pos
  refine ⟨20 + (5*K + 100*A)*2 + placeC, by positivity, ?_⟩
  filter_upwards [hk, hV, eventually_gt_atTop 1] with n htime hmean hn'
  intro hn f hf hb
  have h1 : (1:ℝ) < n := by exact_mod_cast hn'
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos h1
  obtain ⟨hm,hv⟩ := hmean hn
  have hm' : 100*V n/M hn ≤ 100*(A/Real.log n) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hv (by norm_num)
  have he : 20 / (n:ℝ)^2 ≤ 20 / Real.log n :=
    div_le_div_of_nonneg_left (by norm_num) hl (by nlinarith [Real.log_le_sub_one_of_pos h0])
  obtain ⟨j,ht,hj⟩ := htime
  have ht' : (j+1)*b n ≤ ⌊u * (n:ℝ)^2 * Real.log n / π⌋₊ := by
    rw [mul_comm, b]
    omega
  refine (joint_finite hn hn' hm hf hb ht').trans ?_
  calc
    _ ≤ 20 / Real.log n + (5*(K / Real.log n) + 100*(A/Real.log n))*2 +
        placeC / Real.log n := by
      exact add_le_add (add_le_add he (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hj (by norm_num)) hm') (by norm_num))) le_rfl
    _ = _ := by ring

theorem joint_factor {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ f : ℝ → ℝ → ℝ,
      Lip f → Bounded f →
      |jointAt hn f ⌊u * (n:ℝ)^2 * Real.log n / π⌋₊ -
        survival (cornersLaw hn) ⌊u * (n:ℝ)^2 * Real.log n / π⌋₊ * integral f| ≤
        C / Real.log n :=
  joint_factor_from_bounds hu (by positivity : 0 < 2000*π) joint_factor_size

#print axioms joint_factor_size
#print axioms joint_factor_from_bounds
#print axioms joint_factor
end Meeting.Six
