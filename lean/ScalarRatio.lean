import SectionThree

/-!
# Recovering a coefficient from the first moment

The first two terms of the denominator are common to the amplitude and
the exponent in the survival expansion. Division gains one power of log n.
-/

noncomputable section
namespace Meeting.Seven
open Real Filter

variable {c : ℝ}

theorem log_eventually_ge (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop x

/-- Bounds for the denominator used both in division and in rounding the time. -/
theorem denominator_bounds {D : ℕ → ℝ}
    (hD : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |D n / (n:ℝ)^2 - (Real.log n / π + c)| ≤ C / Real.log n) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ D n / (n:ℝ)^2 ∧
      Real.log n / π ≤ 2 * (D n / (n:ℝ)^2) ∧
      (Real.log n)^2 ≤ D n ∧ 2 ≤ D n := by
  obtain ⟨C,hC,h⟩ := hD
  filter_upwards [h, log_eventually_ge 1, log_eventually_ge ((4 + 2*(|c| + C))*π),
    eventually_ge_atTop 1] with n hn hl hx hn1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hp : (0:ℝ) < n := by linarith
  have hl' := (le_div_iff₀ Real.pi_pos).mpr hx
  have hlow := (abs_le.mp (hn.trans (div_le_self hC.le hl))).1
  have hd : 2 ≤ D n / (n:ℝ)^2 := by
    linarith only [hl', hlow, neg_le_abs c, hC, abs_nonneg c]
  have hd' := (le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp hd
  refine ⟨hd, by linarith only [hl', hlow, neg_le_abs c], ?_, ?_⟩
  · have hlog := Real.log_le_sub_one_of_pos hp
    have hsq := pow_le_pow_left₀ (show 0 ≤ Real.log n by linarith) (show Real.log n ≤ n by
      linarith) 2
    linarith only [hsq, hd', sq_nonneg (n:ℝ)]
  · nlinarith only [hd', hn']

private theorem divide_error {x d L K : ℝ} (hl : 0 < L) (hd : L / π ≤ 2*d)
    (he : |x * d| ≤ K / L) : |x| ≤ 2 * π * K / L^2 := by
  have hp : 0 < d := by linarith [div_pos hl Real.pi_pos]
  rw [abs_mul, abs_of_pos hp, le_div_iff₀ hl] at he
  rw [le_div_iff₀ (by positivity)]
  have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ Real.pi_pos).mp hd)
    (show 0 ≤ |x| * L by positivity)
  linarith only [hm, mul_le_mul_of_nonneg_left he Real.pi_pos.le]

/-- If the scaled numerator is p times the main denominator plus b/π,
the first correction to the quotient is b / log n. -/
theorem quotient_rate {D F : ℕ → ℝ} {p b : ℝ}
    (hD : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |D n / (n:ℝ)^2 - (Real.log n / π + c)| ≤ C / Real.log n)
    (hF : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |F n * (D n / (n:ℝ)^2) - (p * (Real.log n / π + c) + b / π)| ≤ C / Real.log n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |F n - (p + b / Real.log n)| ≤ C / (Real.log n)^2 := by
  have hB := denominator_bounds hD
  obtain ⟨C,hC,h⟩ := hD
  obtain ⟨K,hK,k⟩ := hF
  refine ⟨2 * π * (K + |p| *C + |b| *(C + |c|)), by positivity, ?_⟩
  filter_upwards [hB, h, k, log_eventually_ge 1] with n hd hd' hk hl
  set L := Real.log n
  set d := D n / (n:ℝ)^2
  have hl0 : 0 < L := by linarith
  have hdc : |d - L/π| ≤ C + |c| := by
    rw [show d - L/π = (d - (L/π + c)) + c by ring]
    exact (abs_add_le _ _).trans (add_le_add (hd'.trans (div_le_self hC.le hl)) le_rfl)
  apply divide_error hl0 hd.2.1
  rw [show (F n - (p + b/L))*d =
    (F n*d - (p*(L/π + c) + b/π)) - p*(d - (L/π+c)) - b/L*(d - L/π) by
      field_simp [hl0.ne', Real.pi_ne_zero]
      ring]
  calc
    _ ≤ |F n*d - (p*(L/π+c) + b/π)| + |p*(d-(L/π+c))| + |b/L*(d-L/π)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ K/L + |p| *(C/L) + |b|/L*(C+|c|) := by
      rw [abs_mul p, abs_mul (b/L), abs_div, abs_of_pos hl0]
      exact add_le_add (add_le_add hk (mul_le_mul_of_nonneg_left hd' (abs_nonneg p)))
        (mul_le_mul_of_nonneg_left hdc (by positivity))
    _ = _ := by ring

/-- Sum of the two principal modes determines the first correction in A. -/
theorem amplitude_rate {D A E : ℕ → ℝ}
    (hD : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |D n / (n:ℝ)^2 - (Real.log n / π + c)| ≤ C / Real.log n)
    (hE : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |E n / (n:ℝ)^2 - (Real.log n / π + c + 2 * Real.log 2 / π)| ≤ C / Real.log n)
    (hAD : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |E n - A n * D n| ≤ C * (n:ℝ)^2 / Real.log n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |A n - (1 + 2 * Real.log 2 / Real.log n)| ≤ C / (Real.log n)^2 := by
  obtain ⟨C,hC,h⟩ := hE
  obtain ⟨K,hK,k⟩ := hAD
  apply quotient_rate hD
  refine ⟨K + C, by positivity, ?_⟩
  filter_upwards [h, k, eventually_gt_atTop 0] with n he hk hn
  have hp : 0 < (n:ℝ)^2 := by positivity
  rw [one_mul, add_div]
  apply (abs_sub_le _ (E n / (n:ℝ)^2) _).trans
  refine add_le_add ?_ he
  rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hp, abs_sub_comm,
    div_le_iff₀ hp, div_mul_eq_mul_div]
  exact hk

#print axioms denominator_bounds
#print axioms quotient_rate
#print axioms amplitude_rate
end Meeting.Seven
