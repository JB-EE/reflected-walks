import VarTail
import Basics
import Place

/-!
# The joint tail and averaging over two successive times

Removing the alternating mode changes the strict joint tail by half
the test mass at time t+1. The kernel at time t bounds the incoming
mass there by three times the stationary mass. The four signed graphs
then give a bound uniform over the initial state and the test.
-/

noncomputable section
namespace Meeting.Six
open Finset ReflectedWalks.Images ReflectedWalks.Parity
open Meeting.Place Meeting.Three Meeting.Four Meeting.Torus
variable {n : ℕ} {f : ℝ → ℝ → ℝ}

/-- The tested meeting location, restricted to first contacts strictly after t. -/
def jointAt (hn : 0 < n) (f : ℝ → ℝ → ℝ) (t : ℕ) :=
  ∑' k : ℕ, ∑ x : State n, if touch x then
    (cornersLaw hn).a (k + (t+1)) x * eval f (firstSite x) else 0

theorem jointAt_eq (hn : 0 < n) (f : ℝ → ℝ → ℝ) (t : ℕ) :
    jointAt hn f t = joint hn (corner hn) (eval f) t := by
  have h := firstTest_total hn (corner hn) (eval f)
  have ht : HasSum (fun k => firstTest hn (corner hn) (eval f) (k + (t+1)))
      (joint hn (corner hn) (eval f) t) := by
    apply (hasSum_nat_add_iff (f := firstTest hn (corner hn) (eval f)) (t+1)).mpr
    rw [joint_split, add_sub_cancel]
    exact h
  unfold jointAt
  rw [← ht.tsum_eq]
  exact tsum_congr fun k => sum_congr rfl fun x _ => by
    by_cases hx : touch x <;> simp only [hx, ↓reduceIte, mul_zero]
    rfl

theorem jointAt_iter (hn : 0 < n) (f : ℝ → ℝ → ℝ) (t : ℕ) :
    jointAt hn f t = iter Q (fun x => if touch x then 0 else J hn (eval f) x) t (corner hn) := by
  rw [jointAt_eq, joint_iter]

/-- Every contact belongs to at least one signed graph. -/
theorem contact_indicator_le (x : State n) : (if touch x then (1:ℝ) else 0) ≤ contacts x := by
  by_cases hx : touch x
  · rw [if_pos hx]
    obtain ⟨i, hi⟩ := (cover _).mp hx
    have h (s : Sign) (a : Point n) : 0 ≤ (if graph s a = x then (1:ℝ) else 0) := by
      split <;> norm_num
    unfold contacts source
    refine le_trans ?_ (single_le_sum (fun s _ => sum_nonneg (fun a _ => h s a)) (mem_univ i))
    refine le_trans ?_ (single_le_sum (fun a _ => h i a) (mem_univ (firstSite x)))
    rw [if_pos hi]
  rw [if_neg hx, contacts_live x hx]

theorem arrival_late (hn : 0 < n) {t : ℕ} (ht : b n ≤ t) (x z : State n) :
    (pointLaw hn x).a (t+1) z ≤ 3 * uniform z := by
  rw [(pointLaw hn x).step, live_iter hn x t (fun y => transition y z), kernel_apply]
  calc
    _ ≤ ∑ y, 3 * uniform y * transition y z := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : touch y
      · rw [if_pos hy, mul_zero]
        exact mul_nonneg (by unfold uniform; positivity) (transition_pos _ _)
      rw [if_neg hy]
      exact mul_le_mul_of_nonneg_right (ksmall hn ht x y) (transition_pos _ _)
    _ = _ := by simp only [mul_assoc, ← mul_sum, uniform_invariant z]

theorem firstTest_late (hn : 0 < n) {t : ℕ} (ht : b n ≤ t) (x : State n)
    (g : Point n → ℝ) (hg : ∀ a, |g a| ≤ 1) :
    |firstTest hn x g (t+1)| ≤ 6 / (n:ℝ)^2 := by
  unfold firstTest
  refine (abs_avg _ _ ((pointLaw hn x).arrival_nonneg _)).trans ?_
  calc
    _ ≤ ∑ y, 3 * uniform y * contacts y := by
      refine sum_le_sum fun y _ => ?_
      have h : |if touch y then g (firstSite y) else 0| ≤ contacts y := by
        refine le_trans ?_ (contact_indicator_le y)
        split
        · exact hg _
        · exact (abs_zero (α := ℝ)).le
      exact mul_le_mul (arrival_late hn ht x y) h (abs_nonneg _) (by unfold uniform; positivity)
    _ = 3 * avg (uniform (n := n)) contacts := by simp only [avg, mul_sum, mul_assoc]
    _ = _ := by
      rw [contacts_uniform hn, sites]
      push_cast
      field_simp
      ring

/-- At strictly positive times the zero contact columns discard the boundary values. -/
theorem joint_positive (hn : 0 < n) (x : State n) (g : Point n → ℝ)
    {t : ℕ} (ht : 0 < t) :
    joint hn x g t = iter Q (J hn g) t x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [joint_iter, itnext, itnext (J hn g)]
  have e : act Q (fun y => if touch y then 0 else J hn g y) = act Q (J hn g) := by
    funext y
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : touch z
    · simp [Q, hz]
    simp only [if_neg hz]
  rw [e]

theorem joint_smooth_test (hn : 0 < n) (x : State n) (g : Point n → ℝ)
    (hg : ∀ a, |g a| ≤ 1) {t : ℕ} (ht : b n ≤ t) :
    |joint hn x g t - smooth Q (J hn g) t x| ≤ 10 / (n:ℝ)^2 := by
  have h := joint_split hn x g (t+1)
  rw [sum_range_succ, joint_split] at h
  have e : joint hn x g t - smooth Q (J hn g) t x = firstTest hn x g (t+1) / 2 := by
    rw [smooth, ← joint_positive hn x g ((bp hn).trans_le ht),
      ← joint_positive hn x g (Nat.succ_pos t)]
    linarith only [h]
  rw [e, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs := firstTest_late hn ht x g hg
  have h0 : 0 ≤ 1 / (n:ℝ)^2 := by positivity
  simp only [div_eq_mul_inv] at hs h0 ⊢
  linarith only [hs, h0]

theorem joint_smooth (hn : 0 < n) (hb : Bounded f) {t : ℕ} (ht : b n ≤ t) :
    |jointAt hn f t - smooth Q (J hn (eval f)) t (corner hn)| ≤ 10 / (n:ℝ)^2 := by
  rw [jointAt_eq]
  exact joint_smooth_test hn _ _ hb.eval_abs ht

theorem smooth_survival (hn : 0 < n) {t : ℕ} (ht : b n ≤ t) :
    |smooth Q (one _) t (corner hn) - survival (cornersLaw hn) t| ≤ 10 / (n:ℝ)^2 := by
  have hu : J hn (fun _ => 1) = one _ :=
    funext fun x => avg_const _ (pointLaw hn x).mass 1
  have h := joint_smooth_test hn (corner hn) (fun _ => 1) (fun _ => abs_one.le) ht
  rw [joint_one, hu, abs_sub_comm] at h
  exact h

#print axioms jointAt_eq
#print axioms jointAt_iter
#print axioms contact_indicator_le
#print axioms arrival_late
#print axioms firstTest_late
#print axioms joint_positive
#print axioms joint_smooth_test
#print axioms joint_smooth
#print axioms smooth_survival
end Meeting.Six
