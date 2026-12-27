import SectionThree

/-!
# Convergence from a comparison with integer refinements

Two sizes can be compared through their product. This gives a Cauchy
sequence without choosing a subsequence and retains the explicit error
for every admissible cutoff. A logarithmic cutoff suffices for the
first-order asymptotics.
-/

noncomputable section
namespace Meeting.Three
open Filter Topology

/-- Preserve the cutoff estimate, paying a factor of two for the common multiple. -/
theorem refine_limit_cutoff (f : ℕ → ℝ) {B : ℝ} (hb : 0 < B)
    (h : ∀ (n m k : ℕ), 0 < m → 0 < k → 2*k ≤ n → k^6 ≤ n →
      |f n - f (m*n)| ≤ B/(k:ℝ)^2) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) ∧
      ∀ n k : ℕ, 0 < k → 2*k ≤ n → k^6 ≤ n → |f n - c| ≤ 2*B/(k:ℝ)^2 := by
  have compare (n m k : ℕ) (hk : 0 < k) (hn : 2*k ≤ n) (hn' : k^6 ≤ n)
      (hm : 2*k ≤ m) (hm' : k^6 ≤ m) : |f n - f m| ≤ 2*B/(k:ℝ)^2 := by
    have h₁ := h n m k (by omega) hk hn hn'
    have h₂ := h m n k (by omega) hk hm hm'
    rw [Nat.mul_comm n m, abs_sub_comm] at h₂
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have cauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_gt (2*B/ε)
    have hk₀ : 0 < (k:ℝ) := lt_trans (by positivity) hk
    have hk₁ : 0 < k := Nat.cast_pos.mp hk₀
    have hks : (k:ℝ) ≤ (k:ℝ)^2 := by
      have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk₁
      nlinarith
    have he : 2*B/(k:ℝ)^2 < ε := by
      rw [div_lt_iff₀ (by positivity), mul_comm ε]
      exact (div_lt_iff₀ hε).mp (hk.trans_le hks)
    refine ⟨max (2*k) (k^6), ?_⟩
    intro n hn m hm
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (compare n m k hk₁ (max_le_iff.mp hn).1 (max_le_iff.mp hn).2
      (max_le_iff.mp hm).1 (max_le_iff.mp hm).2) he
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨c,hc,?_⟩
  intro n k hk hn hn'
  apply le_of_tendsto (tendsto_const_nhds.sub hc).abs
  filter_upwards [eventually_ge_atTop (2*k), eventually_ge_atTop (k^6)] with m hm hm'
  exact compare n m k hk hn hn' hm hm'

/-- The choice k = floor(log n / 6) satisfies both size restrictions. -/
theorem refine_limit (f : ℕ → ℝ) {B : ℝ} (hb : 0 < B)
    (h : ∀ (n m k : ℕ), 0 < m → 0 < k → 2*k ≤ n → k^6 ≤ n →
      |f n - f (m*n)| ≤ B/(k:ℝ)^2) :
    ∃ c C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |f n - c| ≤ C / Real.log n := by
  obtain ⟨c,_,hc⟩ := refine_limit_cutoff f hb h
  refine ⟨c, 24 * B, by positivity, ?_⟩
  have ht : ∀ᶠ n : ℕ in atTop, 6 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 6
  filter_upwards [ht, eventually_ge_atTop 1] with n hl hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let k := ⌊Real.log n / 6⌋₊
  have hk : 0 < k := Nat.floor_pos.mpr (by linarith)
  have hu : (k:ℝ) ≤ Real.log n / 6 := Nat.floor_le (by linarith)
  have hk₂ : 2*k ≤ n := by
    have he : 2*(k:ℝ) ≤ n := by linarith [Real.log_le_self hn'.le]
    exact_mod_cast he
  have hk₆ : k^6 ≤ n := by
    have hu' : (k:ℝ) ≤ Real.exp (Real.log n / 6) := by
      linarith [Real.add_one_le_exp (Real.log n / 6)]
    have he := pow_le_pow_left₀ (Nat.cast_nonneg k) hu' 6
    rw [← Real.exp_nat_mul, show ((6:ℕ):ℝ) * (Real.log n / 6) = Real.log n by
      push_cast; ring, Real.exp_log hn'] at he
    exact_mod_cast he
  refine (hc n k hk hk₂ hk₆).trans ?_
  have hlo : Real.log n / 6 < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs : Real.log n ≤ 12*(k:ℝ)^2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  exact (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*B by positivity)).trans_eq (by ring)

#print axioms refine_limit_cutoff
#print axioms refine_limit
end Meeting.Three
