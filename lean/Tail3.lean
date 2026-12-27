import Lattice3
import Alt3

/-!
# Truncating the alternating spectral sum

Split the discarded rectangle into two strips. On either strip,
alternation along each row gives a reciprocal-square
bound in the other coordinate, whose sum telescopes.
-/
noncomputable section
namespace Meeting.Three
open Finset

variable {n M : ℕ}

private theorem row_bound (hn : 0 < n) (x : ℤ) (hx : x ≠ 0) (hxn : |x| ≤ (n:ℤ))
    (a b : ℤ) (ha : -(n:ℤ) ≤ a) (ha' : a ≤ 0) (hb : 0 ≤ b) (hb' : b ≤ n) :
    |∑ y ∈ Icc a b, osc n (x,y)| ≤ 2 / (4 * (x:ℝ)^2) := by
  have hp : 0 < 4 * (x:ℝ)^2 := by positivity
  have hd (y : ℤ) : 4 * (x:ℝ)^2 ≤ part n x + part n y :=
    (part_lower hn x hxn).trans (le_add_of_nonneg_right (part_pos n y))
  have hw (y : ℤ) : weight n (x,y) ≤ 1 / (4 * (x:ℝ)^2) :=
    one_div_le_one_div_of_le hp (hd y)
  have hpos (y : ℤ) : 0 ≤ weight n (x,y) :=
    (one_div_pos.mpr (hp.trans_le (hd y))).le
  have hdec (y z : ℤ) (hyz : |y| ≤ |z|) (hz : |z| ≤ (n:ℤ)) :
      weight n (x,z) ≤ weight n (x,y) :=
    one_div_le_one_div_of_le (hp.trans_le (hd y))
      (add_le_add_left (part_mono hn y z hyz hz) _)
  have hs : Icc a b = Icc a (-1) ∪ Icc 0 b := by
    ext y
    simp only [mem_Icc, mem_union]
    omega
  have hdis : Disjoint (Icc a (-1)) (Icc 0 b) := by
    simp only [disjoint_left, mem_Icc]
    omega
  simp only [osc, ch, mul_assoc, ← mul_sum, abs_mul, signZ_abs, one_mul]
  rw [hs, sum_union hdis]
  refine (abs_add_le _ _).trans ?_
  rw [show 2 / (4 * (x:ℝ)^2) = 1 / (4 * (x:ℝ)^2) + 1 / (4 * (x:ℝ)^2) by ring]
  apply add_le_add
  · refine alt_mono _ _ (fun y => weight n (x,y)) (fun y _ => hpos y)
      ?_ _ (by positivity) (fun _ => hw _)
    intro i j hi hij hj
    apply hdec <;> rw [abs_of_nonpos (show i ≤ 0 by omega)]
    · rw [abs_of_nonpos (show j ≤ 0 by omega)]
      omega
    · omega
  · refine alt_anti _ _ (fun y => weight n (x,y)) (fun y _ => hpos y)
      ?_ _ (by positivity) (fun _ => hw _)
    intro i j hi hij hj
    apply hdec <;> rw [abs_of_nonneg (show 0 ≤ j by omega)]
    · rw [abs_of_nonneg hi]
      omega
    · omega

private def cut (k : ℕ) : Finset ℤ := Icc (-(k:ℤ)) (k:ℤ)

private theorem two_rows {t : ℝ} (ht : 0 < t) :
    2 / (4 * (t + 1)^2) + 2 / (4 * (t + 1)^2) ≤ 1 / t - 1 / (t + 1) := by
  rw [show 2 / (4 * (t + 1)^2) + 2 / (4 * (t + 1)^2) = 1 / (t+1)^2 by field_simp; ring,
    show 1 / t - 1 / (t + 1) = 1 / (t * (t + 1)) by field_simp, sq]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private theorem sum_tail (hm : 0 < M) (hk : M ≤ n) :
    (∑ x ∈ cut n \ cut M, 2 / (4 * (x:ℝ)^2)) ≤ 1 / (M:ℝ) - 1 / (n:ℝ) := by
  induction n, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have eq : cut (k+1) \ cut M =
        insert (-↑(k+1:ℕ)) (insert ↑(k+1:ℕ) (cut k \ cut M)) := by
      ext x
      simp only [cut, mem_Icc, mem_sdiff, mem_insert]
      omega
    rw [eq, sum_insert, sum_insert]
    · simp only [Int.cast_neg, neg_sq, Int.cast_natCast, Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one]
      linarith only [ih, two_rows (t := k) (by exact_mod_cast hm.trans_le hk)]
    · simp only [cut, mem_Icc, mem_sdiff]
      omega
    · simp only [cut, mem_Icc, mem_sdiff, mem_insert]
      omega

private def grid (n : ℕ) (I J : Finset ℤ) :=
  ∑ x ∈ I, ∑ y ∈ J, osc n (x,y)

private theorem grid_symm (n : ℕ) (I J : Finset ℤ) : grid n I J = grid n J I := by
  unfold grid
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [osc, ch, weight, mul_comm (signZ x), add_comm (part n x)]

private theorem strip_bound (hm : 0 < M) (hlt : M < n) (a b : ℤ)
    (ha : -(n:ℤ) ≤ a) (ha' : a ≤ 0) (hb : 0 ≤ b) (hb' : b ≤ n) :
    |grid n (rect n) (Icc a b) - grid n (cut M) (Icc a b)| ≤ 1 / (M:ℝ) := by
  have hi : cut M ⊆ rect n := by
    intro i
    simp only [rect, cut, mem_Icc]
    omega
  have hi' : rect n \ cut M ⊆ cut n \ cut M := by
    intro i
    simp only [rect, cut, mem_Icc, mem_sdiff]
    omega
  have hrow (x : ℤ) (hx : x ∈ rect n \ cut M) :
      |∑ y ∈ Icc a b, osc n (x,y)| ≤ 2 / (4 * (x:ℝ)^2) := by
    simp only [rect, cut, mem_Icc, mem_sdiff] at hx
    exact row_bound (hm.trans hlt) x (by omega) (by rw [abs_le]; omega) a b ha ha' hb hb'
  unfold grid
  rw [← sum_sdiff_eq_sub hi]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hrow).trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg hi' (fun _ _ _ => by positivity)).trans ?_
  exact (sum_tail hm hlt.le).trans (sub_le_self _ (by positivity))

/-- Restricting the discrete symbol to its centred cutoff costs O(1/M). -/
theorem spectral_tail (hm : 0 < M) (hlt : M < n) :
    |spectralAlt n - ∑ p ∈ box M, osc n p| ≤ 20 / (M:ℝ) := by
  rw [spectralAlt, box, sum_product, sum_product]
  change |grid n (rect n) (rect n) - grid n (cut M) (cut M)| ≤ _
  refine (abs_sub_le _ (grid n (cut M) (rect n)) _).trans ?_
  have h₁ : |grid n (rect n) (rect n) - grid n (cut M) (rect n)| ≤ 1 / (M:ℝ) :=
    strip_bound hm hlt _ _ le_rfl (by omega) (by omega) (by omega)
  have h₂ : |grid n (rect n) (cut M) - grid n (cut M) (cut M)| ≤ 1 / (M:ℝ) :=
    strip_bound hm hlt _ _ (by omega) (by omega) (by omega) (by omega)
  rw [grid_symm n (rect n) (cut M)] at h₂
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

#print axioms spectral_tail
end Meeting.Three
