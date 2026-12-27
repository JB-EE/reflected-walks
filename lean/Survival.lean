import Scale

/-!
# Survival from opposite corners on the meeting time scale

The recurrence gives a geometric approximation with denominator equal to
the stationary mean. Its error is already of second order. The leading
limit is unconditional, and the first correction follows from any common
constant term in the two mean estimates with the prescribed gap.
-/
noncomputable section
namespace Meeting.Six
open Meeting.Three Meeting.Seven Real Filter

/-- The block transient and the accumulated recurrence error are each
bounded by a constant depending on u times (log n)⁻². -/
theorem survival_geometric {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |S n (clock u n) - E0 n / M0 n * (1 - 1 / M0 n)^(clock u n)| ≤
        C / (Real.log n)^2 := by
  obtain ⟨K,hK,h⟩ := block_rate hu
  refine ⟨5000*10000^2 + 20*K*10000, by positivity, ?_⟩
  filter_upwards [h, scale, small_V, log_eventually_ge 1, eventually_gt_atTop 0]
    with n hj hs hv hl hn
  obtain ⟨j,ht,hj⟩ := hj
  have ht' : (j+1)*b n + 2 ≤ clock u n := by
    rw [Nat.mul_comm]
    exact ht
  have hl' : 0 < Real.log n := by linarith
  have hp := div_nonneg (vp hn).le hv.1.le
  apply (walk_rec hn hs.1 hs.2.1 hs.2.2.1 ht').trans
  calc
    _ ≤ 5000*(10000/Real.log n)^2 + 20*(K/Real.log n)*(10000/Real.log n) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hv.2 2) (by norm_num))
        (mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num)) hv.2 hp (by positivity))
    _ = _ := by ring

/-- The exponential limit does not require the constant term in the trace. -/
theorem survival_leading {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |S n (clock u n) - Real.exp (-u)| ≤ C / Real.log n := by
  have h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |M0 n / (n:ℝ)^2 - Real.log n/π| ≤ C ∧
      |E0 n / (n:ℝ)^2 - M0 n / (n:ℝ)^2| ≤ C := by
    refine ⟨|leadingC| + 1000, by positivity, ?_⟩
    filter_upwards [gap_bounded, eventually_gt_atTop 1] with n hg hn
    have hp : 0 < n := by omega
    rw [m_div hp, e_div hp, ← gap_eq]
    exact ⟨(stationary_leading hn).trans ((le_abs_self _).trans (le_add_of_nonneg_right
      (by norm_num))), hg.trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  obtain ⟨K,hK,hk⟩ := leading_power hu h
  obtain ⟨C,hC,hc⟩ := survival_geometric hu
  refine ⟨C + K, by positivity, ?_⟩
  filter_upwards [hk, hc, log_eventually_ge 1] with n hn he hl
  rw [add_div C K]
  apply (abs_sub_le _ (E0 n / M0 n * (1 - 1 / M0 n)^(clock u n)) _).trans
  exact add_le_add (he.trans (div_le_div_of_nonneg_left hC.le (by linarith) (by nlinarith))) hn

/-- Transfer the constant in the two mean expansions to the first
correction in survival. No choice of representation of c is required. -/
theorem abstract_survival {c : ℝ}
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |stationaryMean n - (Real.log n / π + c)| ≤ C / Real.log n ∧
      |cornerMean n - (Real.log n / π + c + 2 * Real.log 2 / π)| ≤ C / Real.log n)
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |S n (clock u n) - Real.exp (-u) * (1 + (2 * Real.log 2 + π * c * u) / Real.log n)| ≤
        C / (Real.log n)^2 := by
  obtain ⟨B,hB,hb⟩ := h
  have hm : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |M0 n / (n:ℝ)^2 - (Real.log n / π + c)| ≤ C / Real.log n := by
    refine ⟨B,hB,?_⟩
    filter_upwards [hb, eventually_gt_atTop 0] with n h hn
    rw [m_div hn]
    exact h.1
  have he : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |E0 n / (n:ℝ)^2 - (Real.log n / π + c + 2 * Real.log 2 / π)| ≤ C / Real.log n := by
    refine ⟨B,hB,?_⟩
    filter_upwards [hb, eventually_gt_atTop 0] with n h hn
    rw [e_div hn]
    exact h.2
  have ha := amplitude_rate (A := fun n => E0 n / M0 n) hm he (by
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [small_V, log_eventually_ge 1] with n hp hl
    rw [div_mul_cancel₀ _ hp.1.ne', sub_self, abs_zero]
    exact div_nonneg (by positivity) (by linarith))
  obtain ⟨K,hK,hk⟩ := principal_rate hm ha hu
  obtain ⟨C,hC,hc⟩ := survival_geometric hu
  refine ⟨C + K, by positivity, ?_⟩
  filter_upwards [hk, hc] with n hn h
  rw [add_div C K]
  exact (abs_sub_le _ (E0 n / M0 n * (1 - 1 / M0 n)^(clock u n)) _).trans (add_le_add h hn)

/-- First survival correction, conditional on the square trace estimate. -/
theorem survival_sharp (ey : squareEstimate) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |S n (clock u n) - Real.exp (-u) * (1 + (2 * Real.log 2 + π * cR * u) / Real.log n)| ≤
        C / (Real.log n)^2 :=
  abstract_survival (conditional_rate ey) hu

#print axioms survival_geometric
#print axioms survival_leading
#print axioms abstract_survival
#print axioms survival_sharp
end Meeting.Six
