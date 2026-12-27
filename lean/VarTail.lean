import VarLaw

/-!
# Exact survival and joint tails

An arrival at time t can be a first contact. Restricting its final state
to the live set gives the strict tail. For the joint law we also prove
that the continuation formula equals the sum over later first contacts.
-/

noncomputable section
namespace Meeting.Six
open Finset ReflectedWalks.Images ReflectedWalks.Parity Meeting.Torus Meeting.Four Meeting.Three

variable {n : ℕ} (hn : 0 < n)

private theorem iter_live_zero (g : State n → ℝ) (t : ℕ) (x : State n) (hx : touch x) :
    iter Q (fun y => if touch y then 0 else g y) t x = 0 := by
  cases t with
  | zero => simp [iter, hx]
  | succ t => simp [iter, act, Q, hx]

/-- The arrival recursion and the killed kernel agree even at time zero. -/
theorem live_iter (x : State n) (t : ℕ) (g : State n → ℝ) :
    ∑ y, (if touch y then 0 else (pointLaw hn x).a t y) * g y =
      iter Q (fun y => if touch y then 0 else g y) t x := by
  let h := fun y => if touch y then 0 else g y
  have he : ∑ y, (if touch y then 0 else (pointLaw hn x).a t y) * g y =
      avg ((pointLaw hn x).a t) h := by
    exact sum_congr rfl fun y _ => by by_cases hy : touch y <;> simp [h, hy]
  rw [he]
  clear he
  induction t generalizing x with
  | zero => rw [point_initial, iter]
  | succ t ih =>
    rw [backward]
    by_cases hx : touch x
    · rw [if_pos hx, iter_live_zero _ _ _ hx]
    rw [if_neg hx, iter, act]
    refine sum_congr rfl fun y _ => ?_
    rw [ih, Q, if_neg hx]
    by_cases hy : touch y
    · rw [if_pos hy, iter_live_zero _ _ _ hy, mul_zero, zero_mul]
    · rw [if_neg hy]

theorem survival_iter (x : State n) (t : ℕ) :
    survival (pointLaw hn x) t = iter Q (fun y => if touch y then 0 else 1) t x := by
  simpa only [mul_one, survival] using live_iter hn x t (fun _ => 1)

theorem survival_corners (t : ℕ) :
    survival (cornersLaw hn) t = iter Q (fun y => if touch y then 0 else 1) t (corner hn) :=
  survival_iter hn _ t

/-- The resolvent equation with the extension by zero on the full state space. -/
theorem e_act_Q (x : State n) :
    e hn x = (if touch x then 0 else 1) + act Q (e hn) x := by
  rw [e_poisson hn x, act]
  by_cases hx : touch x
  · simp [Q, hx]
  rw [if_neg hx, if_neg hx]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [Q, if_neg hx]
  by_cases hy : touch y
  · rw [if_pos hy, e_poisson hn y, if_pos hy, mul_zero, zero_mul]
  · rw [if_neg hy]

/-- The value of the test function at contacts occurring at the specified time,
weighted by their probabilities. -/
def firstTest (x : State n) (f : Point n → ℝ) (k : ℕ) :=
  avg ((pointLaw hn x).a k) (fun y => if touch y then f (firstSite y) else 0)

/-- Expectation of the eventual contact test, restricted to survival past t. -/
def joint (x : State n) (f : Point n → ℝ) (t : ℕ) :=
  ∑ y, (if touch y then 0 else (pointLaw hn x).a t y) * J hn f y

theorem joint_iter (x : State n) (f : Point n → ℝ) (t : ℕ) :
    joint hn x f t = iter Q (fun y => if touch y then 0 else J hn f y) t x :=
  live_iter hn x t (J hn f)

theorem joint_one (x : State n) (t : ℕ) :
    joint hn x (fun _ => 1) t = survival (pointLaw hn x) t := by
  have hu (y : State n) : J hn (fun _ => 1) y = 1 :=
    avg_const _ (pointLaw hn y).mass 1
  simp only [joint, hu, mul_one, survival]

theorem firstTest_total (x : State n) (f : Point n → ℝ) :
    HasSum (firstTest hn x f) (J hn f x) := by
  rw [J_reward]
  exact reward_sum hn _ x

private theorem joint_next (x : State n) (f : Point n → ℝ) (t : ℕ) :
    joint hn x f t = avg ((pointLaw hn x).a (t+1)) (J hn f) := by
  rw [last_step]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : touch y
  · simp [hy]
  · simp only [if_neg hy]
    rw [J_harmonic hn f y, if_neg hy]

/-- A finite prefix of the joint law plus the continuation recovers the full law. -/
theorem joint_split (x : State n) (f : Point n → ℝ) (t : ℕ) :
    ∑ k ∈ range (t+1), firstTest hn x f k = J hn f x - joint hn x f t := by
  let F := fun k => avg ((pointLaw hn x).a k) (J hn f)
  have step (k : ℕ) : firstTest hn x f k = F k - F (k+1) := by
    unfold F
    rw [← joint_next, eq_sub_iff_add_eq, firstTest, joint, avg, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : touch y
    · rw [if_pos hy, if_pos hy, J_harmonic hn f y, if_pos hy]
      ring
    · simp [hy]
  rw [sum_congr rfl (fun k _ => step k), sum_range_sub', joint_next]
  exact congrArg (· - F (t+1)) (point_initial hn x _)

/-- The continuation is exactly the joint test summed over first contacts after t. -/
theorem joint_tail (x : State n) (f : Point n → ℝ) (t : ℕ) :
    HasSum (fun k => if t < k then firstTest hn x f k else 0) (joint hn x f t) := by
  have h : HasSum (fun k => if t < k then 0 else firstTest hn x f k)
      (∑ k ∈ range (t+1), firstTest hn x f k) := by
    have hz (k : ℕ) (hk : k ∉ range (t+1)) :
        (if t < k then 0 else firstTest hn x f k) = 0 := by
      rw [mem_range] at hk
      exact if_pos (by omega)
    have he : ∑ k ∈ range (t+1), (if t < k then 0 else firstTest hn x f k) =
        ∑ k ∈ range (t+1), firstTest hn x f k :=
      sum_congr rfl fun k hk => if_neg (by rw [mem_range] at hk; omega)
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero hz
  have hs := (firstTest_total hn x f).sub h
  rw [joint_split, sub_sub_cancel] at hs
  exact hs.congr_fun fun k => by split <;> simp

#print axioms live_iter
#print axioms survival_iter
#print axioms survival_corners
#print axioms e_act_Q
#print axioms joint_iter
#print axioms joint_one
#print axioms firstTest_total
#print axioms joint_split
#print axioms joint_tail
end Meeting.Six
