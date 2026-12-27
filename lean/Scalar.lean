import ScalarPower

/-!
# First correction to the principal term in survival
-/
noncomputable section
namespace Meeting.Seven
open Real Filter

variable {c : ℝ}

private theorem linear_error {x a b K L : ℝ} (hl : 1 ≤ L) (hk : 0 < K)
    (h : |x - (a + b/L)| ≤ K / L^2) : |x - a| ≤ (K + |b|)/L := by
  have hl' : 0 < L := by linarith
  rw [add_div]
  apply (abs_sub_le _ (a + b/L) _).trans
  rw [add_sub_cancel_left, abs_div, abs_of_pos hl']
  exact add_le_add (h.trans (div_le_div_of_nonneg_left hk.le hl' (by nlinarith))) le_rfl

private theorem exp_error {x a b K L : ℝ}
    (hl : 1 ≤ L) (hL : K + |b| ≤ L) (hk : 0 < K)
    (h : |x - (a + b/L)| ≤ K / L^2) :
    |Real.exp x - Real.exp a * (1 + b/L)| ≤
      Real.exp a * ((K + |b|)^2 + K) / L^2 := by
  have hl' : 0 < L := by linarith
  have hf := linear_error hl hk h
  have hf' := hf.trans ((div_le_one hl').mpr hL)
  have hq := Real.abs_exp_sub_one_sub_id_le hf'
  rw [show Real.exp x = Real.exp a * Real.exp (x-a) by rw [← Real.exp_add]; ring_nf,
    ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos a), mul_div_assoc, add_div]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos a).le
  rw [show Real.exp (x-a) - (1+b/L) =
      Real.exp (x-a) - 1 - (x-a) + (x - (a + b/L)) by ring]
  apply (abs_add_le _ _).trans
  apply add_le_add _ h
  apply hq.trans
  simpa only [sq_abs, div_pow] using pow_le_pow_left₀ (abs_nonneg _) hf 2

/-- The correction from the spectral power alone. -/
theorem power_rate {D : ℕ → ℝ}
    (hD : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |D n / (n:ℝ)^2 - (Real.log n / π + c)| ≤ C / Real.log n)
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |(1 - 1 / D n)^⌊u * (n:ℝ)^2 * Real.log n / π⌋₊ -
        Real.exp (-u) * (1 + π * c * u / Real.log n)| ≤ C / (Real.log n)^2 := by
  obtain ⟨K,hK,h⟩ := log_power_rate hD hu
  refine ⟨Real.exp (-u) * ((K + |π * c * u|)^2 + K), by positivity, ?_⟩
  filter_upwards [h, denominator_bounds hD, log_eventually_ge 1,
    log_eventually_ge (K + |π * c * u|)] with n hn hd hl hL
  have hd' : 0 < 1 - 1 / D n := by
    have hp : 0 < D n := by linarith only [hd.2.2.2]
    exact sub_pos.mpr ((div_lt_one hp).mpr (by linarith only [hd.2.2.2]))
  have he := exp_error hl hL hK hn
  rw [Real.exp_nat_mul, Real.exp_log hd'] at he
  exact he

private theorem product_error {x y a b p K C L : ℝ}
    (hl : 1 ≤ L) (hK : 0 < K) (hC : 0 < C) (hp : 0 < p)
    (hx : |x - (1 + a/L)| ≤ K/L^2) (hy : |y - p * (1 + b/L)| ≤ C/L^2) :
    |x*y - p*(1+(a+b)/L)| ≤ ((K+|a|)*(C+|p*b|) + p*K + C)/L^2 := by
  have hx' := linear_error hl hK hx
  have hy' := linear_error (x := y) (a := p) (b := p*b) hl hC
    (by rw [show p + p*b/L = p*(1+b/L) by ring]; exact hy)
  rw [show x*y - p*(1+(a+b)/L) =
    (x - 1)*(y - p) + p*(x - (1 + a/L)) + (y - p*(1 + b/L)) by ring]
  calc
    _ ≤ |(x - 1)*(y - p)| + |p*(x - (1 + a/L))| + |y - p*(1 + b/L)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (K+|a|)/L * ((C+|p*b|)/L) + p*(K/L^2) + C/L^2 := by
      rw [abs_mul, abs_mul p, abs_of_pos hp]
      exact add_le_add (add_le_add (mul_le_mul hx' hy' (abs_nonneg _) ((abs_nonneg _).trans hx'))
        (mul_le_mul_of_nonneg_left hx hp.le)) hy
    _ = _ := by ring

/-- The amplitude and the power supply the two summands in the correction. -/
theorem principal_rate {D A : ℕ → ℝ}
    (hD : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |D n / (n:ℝ)^2 - (Real.log n / π + c)| ≤ C / Real.log n)
    (hA : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |A n - (1 + 2 * Real.log 2 / Real.log n)| ≤ C / (Real.log n)^2)
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |A n * (1 - 1 / D n)^⌊u * (n:ℝ)^2 * Real.log n / π⌋₊ -
        Real.exp (-u) * (1 + (2 * Real.log 2 + π * c * u) / Real.log n)| ≤
      C / (Real.log n)^2 := by
  obtain ⟨K,hK,h⟩ := hA
  obtain ⟨C,hC,k⟩ := power_rate hD hu
  refine ⟨(K + |2 * Real.log 2|) * (C + |Real.exp (-u) * (π * c * u)|) +
    Real.exp (-u) * K + C, by positivity, ?_⟩
  filter_upwards [h, k, log_eventually_ge 1] with n hn hk hl
  exact product_error hl hK hC (Real.exp_pos _) hn hk

/-- A logarithmic number of full mixing blocks fits before the observation
time. The elementary inequality j+1 ≤ 2^j suffices for the geometric tail. -/
theorem block_rate {u : ℝ} (hu : 0 < u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ j : ℕ,
      (Meeting.Torus.sites n * 4 + Meeting.Torus.sites n) * (j+1) + 2 ≤
        ⌊u * (n:ℝ)^2 * Real.log n / π⌋₊ ∧
      ((1:ℝ)/2)^j ≤ K / Real.log n := by
  let K := 40 * π / u
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [log_eventually_ge (2*K), eventually_ge_atTop 1] with n hl hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ (n:ℝ)^2 := by nlinarith
  have hL : 0 < Real.log n := by linarith
  have hq : 2 ≤ Real.log n / K := (le_div_iff₀ hK).mpr hl
  let j := ⌊Real.log n / K⌋₊
  refine ⟨j, Nat.le_floor ?_, ?_⟩
  · have hj : (j:ℝ) ≤ Real.log n / K := Nat.floor_le (by positivity)
    have hb : 20 * ((j:ℝ) + 1) + 2 ≤ 40 * (Real.log n / K) := by linarith
    unfold Meeting.Torus.sites
    push_cast
    calc
      _ ≤ (n:ℝ)^2 * (40 * (Real.log n / K)) := by
        linarith only [hs, mul_le_mul_of_nonneg_left hb (sq_nonneg (n:ℝ))]
      _ = _ := by
        unfold K
        field_simp [hu.ne', Real.pi_ne_zero]
        ring
  · have hp : (j:ℝ) + 1 ≤ 2^j := by
      exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
    have hle := (Nat.lt_floor_add_one (Real.log n / K)).le.trans hp
    rw [one_div_pow, div_le_div_iff₀ (by positivity) hL, one_mul, mul_comm K]
    exact (div_le_iff₀ hK).mp hle

#print axioms power_rate
#print axioms principal_rate
#print axioms block_rate
end Meeting.Seven
