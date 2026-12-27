import PlaceJoint
import Smooth

/-!
# Separating time and location at finite n

Center the continuation value under the full stationary distribution.
Its stationary mean includes time-zero meetings, as does the estimate
for the folded test. Both killed evolutions discard boundary values
after the first step.
-/

noncomputable section
namespace Meeting.Six
open Finset ReflectedWalks.Images ReflectedWalks.Parity
open Meeting.Place Meeting.Three Meeting.Four Meeting.Torus
variable {n : ℕ} {f : ℝ → ℝ → ℝ}

private theorem centered_smooth (g : State n → ℝ) (c : ℝ) (t : ℕ) (x : State n) :
    smooth Q (fun y => g y - c) t x =
      smooth Q g t x - smooth Q (one _) t x * c := by
  have he (k : ℕ) : iter Q (fun y => g y - c) k x =
      iter Q g k x - iter Q (one _) k x * c := by
    rw [kernel_apply, kernel_apply Q g, kernel_apply Q (one _)]
    simp only [one, mul_one, mul_sub, sum_sub_distrib, ← sum_mul]
  rw [smooth, he, he, smooth, smooth]
  ring

private theorem smooth_unit_abs (t : ℕ) (x : State n) :
    |smooth Q (one _) t x| ≤ 1 := by
  have h (k : ℕ) : 0 ≤ iter Q (one _) k x := by
    rw [kernel_apply]
    exact sum_nonneg fun y _ => mul_nonneg (ki q0 k x y) zero_le_one
  rw [smooth, abs_le]
  constructor <;> linarith only [h t, h (t+1), qunit t x, qunit (t+1) x]

theorem joint_finite (hn : 0 < n) (hn' : 1 < n) (hm : 0 < M hn)
    (hf : Lip f) (hb : Bounded f) {k t : ℕ} (ht : (k+1)*b n ≤ t) :
    |jointAt hn f t - survival (cornersLaw hn) t * integral f| ≤
      20 / (n:ℝ)^2 + (5*((1:ℝ)/2)^k + 100*V n/M hn)*2 + placeC / Real.log n := by
  let g := J hn (eval f)
  let c := avg uniform g
  have hg : ∀ x, |g x| ≤ 1 := J_bound hn _ hb.eval_abs
  have hc : |c| ≤ 1 := (abs_avg _ g up).trans
    ((avg_mono up (g := fun _ => 1) (fun x _ => hg x)).trans_eq
      (avg_const _ (uniform_unit hn) 1))
  have hsize : size (fun x => g x - c) 2 := by
    apply size_le hn
    intro x
    exact (abs_sub _ _).trans ((add_le_add (hg x) hc).trans (by norm_num))
  have hc0 : avg uniform (fun x => g x - c) = 0 := by
    rw [avg_sub uniform g (fun _ => c), avg_const _ (uniform_unit hn)]
    exact sub_self _
  have hs := smooth_estimate hn hm (by norm_num : (0:ℝ) ≤ 2) hsize hc0 (corner hn) ht
  rw [centered_smooth] at hs
  have hplace : |c - integral f| ≤ placeC / Real.log n := by
    have he : c = avg (stationaryLaw hn).w (fun x => eval f (firstSite x)) := J_uniform hn _
    rw [he]
    exact (place hn' hf).1
  have ht' : b n ≤ t := (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans ht
  have hu : |smooth Q (one _) t (corner hn) * (c - integral f)| ≤ placeC / Real.log n := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (smooth_unit_abs _ _)).trans hplace
  have hv : |(smooth Q (one _) t (corner hn) - survival (cornersLaw hn) t) * integral f| ≤
      10 / (n:ℝ)^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb.integral_abs).trans (smooth_survival hn ht')
  have hj : |jointAt hn f t - smooth Q g t (corner hn)| ≤ 10 / (n:ℝ)^2 := joint_smooth hn hb ht'
  rw [abs_le] at hs hu hv hj ⊢
  simp only [div_eq_mul_inv] at hs hu hv hj ⊢
  constructor <;> linarith only [hs.1, hs.2, hu.1, hu.2, hv.1, hv.2, hj.1, hj.2]

#print axioms joint_finite
end Meeting.Six
