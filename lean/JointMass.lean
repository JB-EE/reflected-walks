import PlaceProfile

/-!
# Order and scaling of the tested joint tails

The continuation formula writes each tail as two finite sums with
nonnegative weights. Subtracting from the time-zero tail isolates the
weighted first contacts up to and including the scaled threshold.
-/

noncomputable section
namespace Meeting.Box
open Finset Meeting.Six Meeting.Place Meeting.Torus Meeting.Four Meeting.Three

theorem tail_mono {f g : ℝ → ℝ → ℝ} (h : ∀ x y, f x y ≤ g x y) (u : ℝ) (n : ℕ) :
    testedTail u f n ≤ testedTail u g n := by
  by_cases hn : 0 < n
  · simp only [testedTail, dif_pos hn, jointAt_eq, joint, J, avg, eval]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ?_
    · exact sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (h _ _) ((pointLaw hn y).pos z)
    · split
      · exact le_rfl
      · exact (pointLaw hn (corner hn)).arrival_nonneg _ _
  · simp [testedTail, hn]

theorem tail_mul (d : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ) (n : ℕ) :
    testedTail u (fun x y => d * f x y) n = d * testedTail u f n := by
  by_cases hn : 0 < n
  · simp only [testedTail, dif_pos hn, jointAt_eq, joint, J, avg, eval, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp [testedTail, hn]

theorem tail_sub (f : ℝ → ℝ → ℝ) (u : ℝ) {n : ℕ} (hn : 0 < n) :
    testedTail 0 f n - testedTail u f n =
      ∑ k ∈ range (clock u n + 1), firstTest hn (corner hn) (eval f) k := by
  have ht : clock 0 n = 0 := by simp [clock]
  rw [testedTail, dif_pos hn, ht, jointAt_zero, testedTail, dif_pos hn,
    jointAt_eq, joint_split, J_corners]

#print axioms tail_mono
#print axioms tail_mul
#print axioms tail_sub
end Meeting.Box
