import Common3
/-! Endpoint estimates for alternating sums on arbitrary integer intervals. -/
noncomputable section
namespace Meeting.Three
open Finset

private theorem alternating (a b : ℤ) (f : ℤ → ℝ) (ab : a ≤ b)
    (pos : ∀ i ∈ Icc a b, 0 ≤ f i)
    (dec : ∀ i j, a ≤ i → i ≤ j → j ≤ b → f j ≤ f i) :
    0 ≤ signZ a * ∑ i ∈ Icc a b, signZ i * f i ∧
    signZ a * ∑ i ∈ Icc a b, signZ i * f i ≤ f a := by
  have sq : signZ a * signZ a = 1 := by unfold signZ; split <;> norm_num
  obtain he | hlt := eq_or_lt_of_le ab
  · subst b
    rw [Icc_self, sum_singleton, ← mul_assoc, sq, one_mul]
    exact ⟨pos a (by simp),le_rfl⟩
  have hs : Icc a b = insert a (Icc (a+1) b) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  have tail := alternating (a+1) b f (by omega)
    (fun i hi => pos i (by simp only [mem_Icc] at *; omega))
    (fun i j hi hij hj => dec i j (by omega) hij hj)
  simp only [signZ_succ, neg_mul] at tail
  rw [hs, sum_insert (by simp), mul_add, ← mul_assoc, sq, one_mul]
  have d := dec a (a+1) le_rfl (by omega) (by omega)
  constructor <;> linarith only [tail.1,tail.2,d]
termination_by (b-a).toNat
decreasing_by omega

theorem alt_anti (a b : ℤ) (f : ℤ → ℝ) (pos : ∀ i ∈ Icc a b, 0 ≤ f i)
    (dec : ∀ i j, a ≤ i → i ≤ j → j ≤ b → f j ≤ f i)
    (B : ℝ) (hb : 0 ≤ B) (ha : a ≤ b → f a ≤ B) :
    |∑ i ∈ Icc a b, signZ i * f i| ≤ B := by
  by_cases ab : a ≤ b
  · have h := alternating a b f ab pos dec
    have e := (abs_of_nonneg h.1).trans_le (h.2.trans (ha ab))
    rwa [abs_mul, signZ_abs, one_mul] at e
  simp [Icc_eq_empty_of_lt (lt_of_not_ge ab), hb]

theorem alt_mono (a b : ℤ) (f : ℤ → ℝ) (pos : ∀ i ∈ Icc a b, 0 ≤ f i)
    (inc : ∀ i j, a ≤ i → i ≤ j → j ≤ b → f i ≤ f j)
    (B : ℝ) (hb : 0 ≤ B) (ha : a ≤ b → f b ≤ B) :
    |∑ i ∈ Icc a b, signZ i * f i| ≤ B := by
  have sign (i : ℤ) : signZ (-i) = signZ i := by
    unfold signZ; split <;> split <;> first | rfl | omega
  have s : ∑ i ∈ Icc a b, signZ i * f i =
      ∑ i ∈ Icc (-b) (-a), signZ i * f (-i) := by
    apply sum_bij' (fun i _ => -i) (fun i _ => -i)
    · intros; simp
    · intros; simp
    · intro i _; rw [sign, neg_neg]
    · intro i hi; simp only [mem_Icc] at *; omega
    · intro i hi; simp only [mem_Icc] at *; omega
  rw [s]
  exact alt_anti _ _ (fun i => f (-i))
    (fun i hi => pos _ (by simp only [mem_Icc] at *; omega))
    (fun i j hi hij hj => inc (-j) (-i) (by omega) (by omega) (by omega))
    B hb (fun h => by simp only [neg_neg]; exact ha (by omega))

#print axioms alt_anti
#print axioms alt_mono
end Meeting.Three
