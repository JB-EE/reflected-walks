import FreqBound
import Mod4Moment

/-!
# Real cosine representation of the torus kernel

Negating the first frequency preserves the coefficient and conjugates
one factor of the character. Pairing these terms yields the product of
two real cosines used by the walk's transition formula.
-/

noncomputable section
namespace Meeting.Four
open Finset ReflectedWalks.Images
open scoped Real ComplexConjugate

variable {L : ℕ} [NeZero L]

private lemma kernel_coeff_neg (i j : Fin L) : coeff (-i) j = coeff i j := by
  by_cases hi : i = 0
  · simp [hi]
  have hi0 : i.val ≠ 0 := by simpa only [Ne, Fin.ext_iff, Fin.val_zero] using hi
  have hv : (-i).val = L - i.val := by
    have hs : (i + -i).val = 0 := by simp
    rw [Fin.val_add_eq_ite] at hs
    split at hs <;> omega
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have ha : π * ((L : ℝ) - i.val) / L = π - π * i.val / (L : ℝ) := by
    field_simp
    ring
  rw [coeff, coeff, hv, Nat.cast_sub i.isLt.le, ha, Real.sin_pi_sub]

private lemma kernel_real (x y : Fin L) :
    K (x,y) = ∑ i : Grid L, coeff i.1 i.2 * ((char1 i.1 x).re * (char1 i.2 y).re) := by
  let f (i : Grid L) := ((coeff i.1 i.2 : ℂ) * (char1 i.1 x * char1 i.2 y)).re
  have h₁ : K (x,y) = ∑ i, f i := by simp only [K, series, wave, Complex.re_sum, f]
  have h₂ : K (x,y) = ∑ i : Grid L, f (-i.1, i.2) := by
    rw [h₁]
    symm
    exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.neg (Fin L)) (Equiv.refl (Fin L)))
      _ _ (fun _ => rfl)
  have hc (i : Fin L) : char1 (-i) x = conj (char1 i x) := by
    rw [char1, char1, map_neg, neg_mul, AddChar.map_neg_eq_conj]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  calc
    _ = K (x,y) + K (x,y) := two_mul _
    _ = (∑ i, f i) + (∑ i : Grid L, f (-i.1, i.2)) := congrArg₂ (· + ·) h₁ h₂
    _ = _ := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [f, kernel_coeff_neg, hc, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul]
      ring

/-- The two unsigned distances give the same kernel as the torus coordinates. -/
theorem K_low {L : ℕ} [NeZero L] (x y : Fin L) :
    K (low x, low y) = K (x,y) := by
  have h (i z : Fin L) : (char1 i (low z)).re = (char1 i z).re := by
    rcases low_cases z with hz|hz
    · rw [hz]
    · rw [hz, char1, char1, map_neg, mul_neg, AddChar.map_neg_eq_conj, Complex.conj_re]
  simp only [kernel_real, h]

private lemma kernel_axis {n : ℕ} [NeZero (2*n)] (i x y : Fin (2*n)) :
    (char1 i (x-y)).re = Meeting.Torus.axis i x y := by
  have h : char1 i (x-y) = char1 i x * conj (char1 i y) := by
    rw [char1, char1, char1, map_sub, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj]
  rw [h, char1_exp, char1_exp, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_neg,
    sub_neg_eq_add, ← Real.cos_sub]
  rw [Meeting.Torus.axis, Meeting.Torus.freq]
  congr 1
  push_cast
  ring

/-- Exactly the real product of cosines used for the transition probabilities. -/
theorem K_wave {n : ℕ} [NeZero (2*n)] (x y : Point n) :
    K (x-y) = ∑ i : Point n, coeff i.1 i.2 * Meeting.Torus.wave i x y := by
  change K (x.1-y.1, x.2-y.2) = _
  simp only [kernel_real, kernel_axis, Meeting.Torus.wave]

#print axioms K_low
#print axioms K_wave
end Meeting.Four
