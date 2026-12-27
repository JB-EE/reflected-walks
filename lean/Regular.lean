import Refine
import OriginCell
import OriginConverge
noncomputable section
namespace Meeting.Three
open Finset Real Filter
variable {n m k : ℕ}

theorem local_average (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hs : 2*k ≤ n)
    {p : ℤ × ℤ} (hp : p ∈ rect n ×ˢ rect n) :
    |errCell n p - ∑ u ∈ range m ×ˢ range m, errCell (m*n) (subCell m p u)| ≤
      (if p ∈ box (n/k) then 8/(n:ℝ)^2 else 0) + 1000 * (k:ℝ)^4 / (n:ℝ)^3 := by
  let U := range m ×ˢ range m
  let f := fun u => errCell n p - (m:ℝ)^2 * errCell (m*n) (subCell m p u)
  have h : (∑ u ∈ U, f u) = (m:ℝ)^2 *
      (errCell n p - ∑ u ∈ U, errCell (m*n) (subCell m p u)) := by
    simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_sub,
      U,card_product,card_range,Nat.cast_mul,sq]
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^2 by positivity)
  rw [← abs_of_pos (show 0 < (m:ℝ)^2 by positivity), ← abs_mul, ← h,
    abs_of_pos (show 0 < (m:ℝ)^2 by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let B := (if p ∈ box (n/k) then 8/(n:ℝ)^2 else 0) + 1000 * (k:ℝ)^4 / (n:ℝ)^3
  have h0 (u) (hu : u ∈ U) : |f u| ≤ B := by
    unfold B
    split
    · exact (near_cell hm hn hp hu).trans (le_add_of_nonneg_right (by positivity))
    next hf => rw [zero_add]; exact cell_far hm hk hs hp hf hu
  refine (sum_le_sum h0).trans ?_
  simp only [sum_const, U,nsmul_eq_mul,card_product,card_range,Nat.cast_mul,sq,B,le_refl]

theorem near_size (hn : 0 < n) (hk : 0 < k) (hs : 2*k ≤ n) :
    ((#(box (n/k)):ℝ) * (8/(n:ℝ)^2)) ≤ 72/(k:ℝ)^2 := by
  have hh : (2*(n/k:ℕ)+1)*k ≤ 3*n := by
    have := Nat.div_mul_le_self n k
    rw [add_mul,one_mul,mul_assoc]
    omega
  have he : ((2*((n/k:ℕ):ℝ)+1)*(k:ℝ))^2 ≤ (3*(n:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh) _
  rw [box_count]
  push_cast
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [he]

theorem regular_refinement (n m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hs : 2*k ≤ n) (h6 : k^6 ≤ n) :
    |regular n - regular (m*n)| ≤ 4072/(k:ℝ)^2 := by
  have hn : 0 < n := by omega
  rw [refine_sum hm,regular,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p hp =>
    local_average hm hn hk hs hp).trans ?_)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_product,rect_card,show (4072:ℝ) = 72+4000 by norm_num,add_div]
  refine add_le_add (le_trans ?_ (near_size hn hk hs)) ?_
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card (show ((rect n ×ˢ rect n).filter (· ∈ box (n/k))) ⊆
      box (n/k) from fun x hx => (mem_filter.mp hx).2)
  · push_cast
    rw [show (2*(n:ℝ)*(2*n)) * (1000*(k:ℝ)^4/(n:ℝ)^3) = 4000*(k:ℝ)^4/n by
      field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (k:ℝ)^6 ≤ n := by exact_mod_cast h6
    linarith only [he]

theorem regular_limit :
    ∃ c C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |regular n - c| ≤ C / Real.log n :=
  refine_limit regular (by norm_num : (0:ℝ) < 4072) regular_refinement

#print axioms local_average
#print axioms regular_refinement
#print axioms regular_limit
end Meeting.Three
