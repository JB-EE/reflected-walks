import Base4
import Cosecant

/-!
# Exact mean of the meeting-location observable

Under doubling, a mode survives averaging in one coordinate precisely at
the zero and half-period frequencies. The latter contributes a positive
finite sum, denoted by `meanB`. All averages below use counting measure
divided by the number of sites.
-/

noncomputable section
namespace Meeting.Four
open Finset
open scoped Real

variable {L : ℕ} [NeZero L]

/-- The half-period row of the kernel, with the factor `L⁻²` removed. -/
def meanB (L : ℕ) : ℝ :=
  ∑ j : Fin L, 1 / (1 + Real.sin (π * (j.val : ℝ) / (L : ℝ))^2)

theorem meanB_bounds (L : ℕ) : (L : ℝ) / 2 ≤ meanB L ∧ meanB L ≤ L := by
  constructor
  · calc
      _ = ∑ _ : Fin L, (1 : ℝ) / 2 := by simp; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        exact one_div_le_one_div_of_le (by positivity)
          (by linarith [Real.sin_sq_le_one (π * (j.val : ℝ) / (L : ℝ))])
  · calc
      _ ≤ ∑ _ : Fin L, (1 : ℝ) := by
        apply sum_le_sum
        intro j _
        exact div_le_self (by norm_num) (le_add_of_nonneg_right (sq_nonneg _))
      _ = _ := by simp

private def survivor (i : Fin L) : ℝ := if i+i = 0 then 1 else 0

private lemma sum_survivor {m : Fin L} (hm : L = 2 * m.val) (f : Fin L → ℝ) :
    ∑ i, f i * survivor i = f 0 + f m := by
  have hL : 0 < L := NeZero.pos L
  have hm0 : m ≠ 0 := by rw [Ne, Fin.ext_iff, Fin.val_zero]; omega
  have h (i : Fin L) : i + i = 0 ↔ i = 0 ∨ i = m := by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_add_eq_ite]
    split <;> omega
  calc
    _ = ∑ i, ((if i = 0 then f i else 0) + (if i = m then f i else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = 0
      · simp [hi, survivor, Ne.symm hm0]
      · simp [survivor, h i, hi, mul_ite]
    _ = _ := by simp [sum_add_distrib]

private lemma sum_char_double (i : Fin L) :
    ∑ x, char1 i (x+x) = (L : ℂ) * (survivor i : ℂ) := by
  have step (x : Fin L) : char1 i (x+x) = char1 (i+i) x := by
    simp only [char1, map_add, mul_add, add_mul]
  simp only [step, sum_char1, survivor]
  split <;> simp

private lemma sum_char_origin (i : Fin L) :
    ∑ _x : Fin L, char1 i 0 = (L : ℂ) * ((1 : ℝ) : ℂ) := by
  simp [char1, AddChar.map_zero_eq_one]

private lemma sum_K_axes (f g : Fin L → Fin L) (u v : Fin L → ℝ)
    (hf : ∀ i, ∑ x, char1 i (f x) = (L : ℂ) * (u i : ℂ))
    (hg : ∀ j, ∑ y, char1 j (g y) = (L : ℂ) * (v j : ℂ)) :
    (∑ x : Grid L, K (f x.1, g x.2)) =
      (L : ℝ)^2 * ∑ i, ∑ j, coeff i j * v j * u i := by
  have step (i j : Fin L) :
      ∑ x : Grid L, (coeff i j : ℂ) * wave (i,j) (f x.1, g x.2) =
        ↑((L : ℝ)^2 * (coeff i j * v j * u i)) := by
    rw [← mul_sum, Fintype.sum_prod_type]
    simp only [wave, ← mul_sum, ← sum_mul, hf, hg]
    push_cast
    ring
  unfold K series
  rw [← Complex.re_sum, sum_comm, Fintype.sum_prod_type]
  simp only [step, Complex.re_sum, Complex.ofReal_re, mul_sum]

private lemma sin_mid {m : Fin L} (hm : L = 2 * m.val) :
    Real.sin (π * (m.val : ℝ) / (L : ℝ)) = 1 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h : (L : ℝ) = 2 * (m.val : ℝ) := by exact_mod_cast hm
  rw [← Real.sin_pi_div_two]
  congr 1
  rw [div_eq_div_iff hL two_ne_zero, h]
  ring

private lemma zero_row :
    ∑ j : Fin L, coeff 0 j = (((L : ℝ)^2 - 1) / 3) / (L : ℝ)^2 := by
  rw [← csc_sum, sum_div]
  apply sum_congr rfl
  intro j _
  simp [coeff, div_eq_mul_inv, mul_comm]

private lemma mid_row {m : Fin L} (hm : L = 2 * m.val) :
    ∑ j, coeff m j = meanB L / (L : ℝ)^2 := by
  rw [meanB, sum_div]
  apply sum_congr rfl
  intro j _
  rw [coeff, sin_mid hm, one_pow, div_div, mul_comm ((L : ℝ)^2)]

private lemma ht_sum_x {m : Fin L} (hm : L = 2 * m.val) :
    (∑ x : Grid L, K (x.1 + x.1, 0)) = ((L : ℝ)^2 - 1) / 3 + meanB L := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [sum_K_axes (fun x => x+x) (fun _ => 0) survivor (fun _ => 1)
    sum_char_double sum_char_origin]
  simp only [mul_one, ← sum_mul]
  rw [sum_survivor hm, zero_row, mid_row hm]
  field_simp
  ring

private lemma ht_sum_y {m : Fin L} (hm : L = 2 * m.val) :
    (∑ x : Grid L, K (0, x.2 + x.2)) = ((L : ℝ)^2 - 1) / 3 + meanB L := by
  rw [← ht_sum_x hm,
    sum_K_axes (fun _ => 0) (fun x => x+x) (fun _ => 1) survivor
      sum_char_origin sum_char_double,
    sum_K_axes (fun x => x+x) (fun _ => 0) survivor (fun _ => 1)
      sum_char_double sum_char_origin, sum_comm]
  simp only [mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [coeff, coeff, add_comm (Real.sin _ ^ 2)]

private lemma ht_sum_xy {m : Fin L} (hm : L = 2 * m.val) :
    (∑ x : Grid L, K (x+x)) = 5 / 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  change (∑ x : Grid L, K (x.1+x.1, x.2+x.2)) = _
  rw [sum_K_axes (fun x => x+x) (fun x => x+x) survivor survivor
    sum_char_double sum_char_double]
  simp only [← sum_mul, sum_survivor hm]
  simp [coeff, sin_mid hm]
  field_simp
  ring

/-- Exact uniform mean on an even torus, including the centering constant. -/
theorem ht_mean {n : ℕ} (hL : L = 2*n) :
    (∑ x : Grid L, ht x) / (L : ℝ)^2 =
      2/3 + (1/3 + 2 * meanB L) / (L : ℝ)^2 := by
  have hpos : 0 < L := NeZero.pos L
  have hne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  let m : Fin L := ⟨n, by omega⟩
  have hm : L = 2 * m.val := hL
  unfold ht
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ht_sum_x hm, ht_sum_y hm,
    ht_sum_xy hm, sum_const, card_univ, nsmul_eq_mul]
  simp only [Grid, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp
  ring

/-- The error is positive and at most `2/L + 1/(3L²)`. -/
theorem ht_mean_bounds {n : ℕ} (hL : L = 2*n) :
    1 / (L : ℝ) + 1 / (3 * (L : ℝ)^2) ≤ (∑ x : Grid L, ht x) / (L : ℝ)^2 - 2/3 ∧
    (∑ x : Grid L, ht x) / (L : ℝ)^2 - 2/3 ≤ 2 / (L : ℝ) + 1 / (3 * (L : ℝ)^2) := by
  have hpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨lo, hi⟩ := meanB_bounds L
  rw [ht_mean hL, add_sub_cancel_left]
  have combine (c : ℝ) : c / (L : ℝ) + 1 / (3 * (L : ℝ)^2) =
      (c * L + 1/3) / (L : ℝ)^2 := by
    field_simp
    ring
  rw [combine 1, combine 2]
  constructor <;> exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Explicit `O(1/L)` bound in absolute value. -/
theorem ht_mean_error {n : ℕ} (hL : L = 2*n) :
    |(∑ x : Grid L, ht x) / (L : ℝ)^2 - 2/3| ≤ 3 / (L : ℝ) := by
  have hpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hge : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.pos L)
  obtain ⟨lo, hi⟩ := ht_mean_bounds hL
  rw [abs_of_nonneg (le_trans (by positivity) lo)]
  refine hi.trans ?_
  rw [show (3 : ℝ) / L = 2 / (L : ℝ) + 1 / (L : ℝ) by ring]
  exact add_le_add le_rfl (one_div_le_one_div_of_le hpos (by nlinarith))

#print axioms meanB_bounds
#print axioms ht_mean
#print axioms ht_mean_bounds
#print axioms ht_mean_error

end Meeting.Four
