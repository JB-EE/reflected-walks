import Index3
import Shell3

/-!
# The logarithmic term at the origin

Use the entire frequency rectangle. The error of the quadratic approximation
sums to at most π². Restoring the two omitted edges of the symmetric square
adds 4n+1 terms, each bounded by 1/n² before scaling by 1/π².
-/

noncomputable section
namespace Meeting.Three
open Finset Real

variable {n : ℕ}

private theorem rect_size (n : ℕ) : #(rect n) = 2*n := by
  rw [rect, Int.card_Icc]
  omega

private theorem rect_in_box (n : ℕ) : rect n ×ˢ rect n ⊆ box n := by
  have h : rect n ⊆ Icc (-(n:ℤ)) (n:ℤ) := Icc_subset_Icc le_rfl (by omega)
  exact product_subset_product h h

private theorem lattice_sum_error (hn : 0 < n) :
    |(∑ p ∈ rect n ×ˢ rect n, weight n p) -
      (∑ p ∈ rect n ×ˢ rect n, w p) / π^2| ≤ π^2 := by
  have hs := side_pos hn
  rw [sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ rect n ×ˢ rect n, π^2 / side n ^ 2 := by
      apply sum_le_sum
      rintro ⟨i,j⟩ hp
      have h := rect_in_box n hp
      simp only [box, mem_product, mem_Icc] at h
      exact weight_error hn i j (abs_le.mpr h.1) (abs_le.mpr h.2)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_product, rect_size, ← sq, Nat.cast_pow,
        Nat.cast_mul, Nat.cast_ofNat]
      exact mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')

private theorem rim_card (n : ℕ) :
    (#(box n \ (rect n ×ˢ rect n)):ℝ) = 4*(n:ℝ) + 1 := by
  have h : #(Icc (-(n:ℤ)) (n:ℤ)) = 2*n+1 := by rw [Int.card_Icc]; omega
  rw [card_sdiff (rect_in_box n), Nat.cast_sub (card_le_card (rect_in_box n)),
    box, card_product, card_product, h, rect_size]
  push_cast
  ring

private theorem rim_error (hn : 0 < n) :
    |(∑ p ∈ rect n ×ˢ rect n, w p) - S n| ≤ 5 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [abs_sub_comm, S, ← sum_sdiff_eq_sub (rect_in_box n)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ box n \ (rect n ×ˢ rect n), 1/(n:ℝ)^2 := by
      apply sum_le_sum
      rintro ⟨i,j⟩ hp
      simp only [mem_sdiff, box, rect, mem_product, mem_Icc] at hp
      rw [abs_of_nonneg (by unfold w; positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      dsimp only
      rcases (show i = n ∨ j = n by omega) with rfl|rfl
      · rw [Int.cast_natCast]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [Int.cast_natCast]
        exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, rim_card, ← mul_div_assoc, mul_one,
        div_le_iff₀ (by positivity)]
      nlinarith only [hn', sq_nonneg ((n:ℝ) - 1)]

/-- A uniform error constant for the leading logarithm. -/
def originC : ℝ := 1/8 + (π^2 + (5 + (8 + 2*π)) / π^2)

theorem originC_pos : 0 < originC := by unfold originC; positivity

/-- The coefficient of the logarithm at the origin follows without any
asymptotic input about a lattice Green function. -/
theorem origin_leading [NeZero (2*n)] (hn : 0 < n) :
    |Four.green n 0 0 - 2 / π * log n| ≤ originC := by
  have hm : 2 ≤ side n := by
    unfold side
    linarith only [show 1 ≤ (n:ℝ) by exact_mod_cast hn]
  have hc : 1 / (2 * side n ^ 2) ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [hm, sq_nonneg (side n - 2)]
  let R := rect n ×ˢ rect n
  have hr : |(∑ p ∈ R, w p) - 2*π*log n| ≤ 5 + (8 + 2*π) :=
    (abs_sub_le _ (S n) _).trans (add_le_add (rim_error hn) (square_leading hn))
  rw [origin_rect hn, originC]
  refine (abs_sub_le _ (∑ p ∈ R, weight n p) _).trans (add_le_add ?_ ?_)
  · rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact hc
  refine (abs_sub_le _ ((∑ p ∈ R, w p) / π^2) _).trans
    (add_le_add (lattice_sum_error hn) ?_)
  rw [show 2 / π * log n = 2*π*log n / π^2 by have := pi_pos; field_simp; ring,
    ← sub_div, abs_div, abs_of_pos (show 0 < π^2 by positivity)]
  exact div_le_div_of_nonneg_right hr (sq_nonneg _)

#print axioms originC_pos
#print axioms origin_leading
end Meeting.Three
