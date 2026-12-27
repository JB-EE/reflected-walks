import Shell
import Base4
import Aliases

/-! Coefficient and phase estimates in the original frequencies. -/
noncomputable section
namespace Meeting.Four
open Finset Real
open scoped ComplexConjugate
variable {L : ℕ}

theorem coeff_nonneg (i j : Fin L) : 0 ≤ coeff i j := by
  unfold coeff
  positivity

theorem sin_lower (i : Fin L) :
    4 * (freq i:ℝ)^2 ≤ (L:ℝ)^2 * sin (π * i.val / (L:ℝ)) ^ 2 := by
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by have := i.isLt; omega)
  have hx : 2 * (freq i : ℝ) ≤ L := by
    exact_mod_cast (show 2 * freq i ≤ L by unfold freq; omega)
  have h := le_sin_mul (show 0 ≤ 2 * (freq i:ℝ) / L by positivity) ((div_le_iff₀ hp).mpr
    (by simpa only [one_mul] using hx))
  rw [show π / 2 * (2 * (freq i:ℝ) / L) = π * freq i / L by ring] at h
  have e : sin (π * (freq i:ℝ) / L) = sin (π * i.val / (L:ℝ)) := by
    unfold freq
    rcases le_total i.val (L-i.val) with a|a
    · rw [min_eq_left a]
    rw [min_eq_right a, Nat.cast_sub i.isLt.le, show π * ((L:ℝ)-i.val)/L =
      π - π * i.val / L by field_simp; ring, sin_pi_sub]
  rw [e, div_le_iff₀ hp] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  nlinarith only [hs]

theorem coeff_bound (i j : Fin L) :
    coeff i j ≤ 1 / (1 + (freq i:ℝ)^2 + (freq j:ℝ)^2) := by
  rcases eq_or_ne (freq i + freq j) 0 with hz|hz
  · have hi : i.val = 0 := by unfold freq at hz; omega
    have hj : j.val = 0 := by unfold freq at hz; omega
    simp [coeff, freq, hi, hj]
  have big : (1:ℝ) ≤ (freq i:ℝ)^2 + (freq j:ℝ)^2 := by
    rcases Nat.eq_zero_or_pos (freq i) with h|h
    · have hj : (1:ℝ) ≤ freq j := by exact_mod_cast (show 1 ≤ freq j by omega)
      nlinarith
    have hi : (1:ℝ) ≤ freq i := by exact_mod_cast h
    nlinarith
  unfold coeff
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [sin_lower i, sin_lower j, big]

def low (x : Fin L) : Fin L := ⟨freq x, by unfold freq; omega⟩

variable [NeZero L]

theorem low_cases (x : Fin L) : low x = x ∨ low x = -x := by
  rcases le_total x.val (L-x.val) with a|a
  · left
    exact Fin.ext (min_eq_left a)
  right
  apply (ZMod.finEquiv L).injective
  rw [map_neg, zval, zval]
  change ((min x.val (L-x.val):ℕ) : ZMod L) = _
  rw [min_eq_right a, Nat.cast_sub x.isLt.le, ZMod.natCast_self, zero_sub]

theorem real_char (i z : Fin L) : (char1 i z).re =
    cos (2 * (π * (freq i:ℝ) * freq z / L)) := by
  have e : (char1 i z).re = (char1 (low i) (low z)).re := by
    rcases low_cases i with h|h <;> rcases low_cases z with g|g <;>
      simp only [h, g, char1, map_neg, neg_mul, mul_neg, neg_neg,
        AddChar.map_neg_eq_conj, Complex.conj_re]
  rw [e, char1_exp, Complex.exp_ofReal_mul_I_re]
  unfold low
  congr 1
  dsimp only
  ring

theorem char_norm (i z : Fin L) : ‖char1 i z‖ = 1 := by
  rw [char1_exp, Complex.norm_exp_ofReal_mul_I]

theorem product_diff {a b : ℂ} (ha : ‖a‖ = 1) :
    ‖a*b-1‖^2 ≤ 2*(‖a-1‖^2 + ‖b-1‖^2) := by
  have h := norm_add_le (a-1) (a*(b-1))
  rw [show a-1 + a*(b-1) = a*b-1 by ring, norm_mul, ha, one_mul] at h
  nlinarith [sq_nonneg (‖a-1‖-‖b-1‖), pow_le_pow_left₀ (norm_nonneg _) h 2]

def phaseC := 16 * π^2

theorem phaseC_nonneg : 0 ≤ phaseC := by unfold phaseC; positivity

theorem phase (i z : Fin L) {r : ℝ} (hr : (freq z : ℝ) / L ≤ r) :
    ‖char1 i (z+z) - 1‖^2 ≤ phaseC * min 1 ((freq i:ℝ)^2 * r^2) := by
  let a := π * (freq i:ℝ) * freq z / L
  have e : ‖char1 i z - 1‖^2 = 4 * sin a ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      char_norm, Complex.normSq_one, map_one, mul_one, real_char, sin_sq_eq_half_sub]
    unfold a
    ring
  rw [char1_add]
  apply (product_diff (b := char1 i z) (char_norm i z)).trans
  rw [e]
  unfold phaseC
  rcases le_total 1 ((freq i:ℝ)^2 * r^2) with h|h
  · rw [min_eq_left h]
    nlinarith only [sin_sq_le_one a, two_le_pi, sq_nonneg (π-2)]
  rw [min_eq_right h]
  have ha : a ≤ π * freq i * r := by
    unfold a
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hn : 0 ≤ a := by unfold a; positivity
  nlinarith only [(@sin_sq_le_sq a).trans (pow_le_pow_left₀ hn ha 2)]

theorem plane_phase (i z : Grid L) {r : ℝ}
    (hx : (freq z.1:ℝ) / L ≤ r) (hy : (freq z.2:ℝ) / L ≤ r) :
    ‖wave i (twiceSite z) - 1‖^2 ≤ 2*phaseC * (min 1 ((freq i.1:ℝ)^2 * r^2) +
      min 1 ((freq i.2:ℝ)^2 * r^2)) := by
  apply (product_diff (b := char1 i.2 (z.2+z.2)) (char_norm i.1 (z.1+z.1))).trans
  rw [mul_assoc, mul_add phaseC]
  exact mul_le_mul_of_nonneg_left (add_le_add (phase _ _ hx) (phase _ _ hy)) (by norm_num)

#print axioms sin_lower
#print axioms coeff_bound
#print axioms real_char
#print axioms phase
#print axioms plane_phase
end Meeting.Four
