import Smooth
import VarPerron
noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Four Meeting.Torus
variable {n : ℕ}
open Meeting.Three
variable (hn : 0 < n)

variable {r : ℝ} {w : State n → ℝ}

theorem eval_mode (he : ∀ x, act Q w x = r * w x) (f : State n → ℝ) (t : ℕ) :
    avg w (iter Q f t) = r^t * avg w f := by
  induction t with
  | zero => simp [iter]
  | succ t ih =>
    rw [iter,avg,Q_swap]
    simp only [he,show ∀ x : State n, iter Q f t x * (r*w x) =
      r * (w x * iter Q f t x) by intros;ring,← mul_sum]
    rw [← avg, ih,pow_succ']
    ring

theorem eval_mean (hn : 0 < n) (hr : 0 < r) (hr' : r < 1)
    (hw : ∑ x, w x = 1) (he : ∀ x, act Q w x = r*w x) :
    avg w (residual hn) = 1/(1-r) - M hn := by
  unfold avg residual
  rw [show (∑ x, w x * (e hn x - M hn)) = (∑ x, w x * e hn x) - (∑ x, w x) * M hn by
      simp only [mul_sub,sum_sub_distrib,sum_mul],hw,one_mul]
  exact congrArg (· - M hn) ((eq_div_iff (sub_pos.mpr hr').ne').mpr
    ((mul_comm _ _).trans (perron_mean hn hr hw he)))

theorem eig_approx (hn : 0 < n) (hm : 0 < M hn)
    (hr : 0 < r) (hr' : r < 1)
    (hp : ∀ x, 0 ≤ w x) (hw : ∑ x, w x = 1) (he : ∀ x, act Q w x = r*w x)
    {k t : ℕ} (ht : (k+1)*b n ≤ t) (hl : 1/2 ≤ r^t) :
    |1/(1-r) - M hn| ≤ 4 * ((5*((1:ℝ)/2)^k + 100*V n/M hn)*V n) := by
  let f := residual hn
  have heq : avg w (smooth Q f t) =
      (r^t+r^(t+1))/2 * (1/(1-r) - M hn) := by
    rw [← eval_mean hn hr hr' hw he]
    change _ = _ * avg w f
    have hi : avg w (smooth Q f t) = (avg w (iter Q f t)+avg w (iter Q f (t+1)))/2 := by
      simp only [avg,smooth,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
    rw [hi,eval_mode he,eval_mode he]
    ring
  have h : |avg w (smooth Q f t)| ≤ (5*((1:ℝ)/2)^k + 100*V n/M hn)*V n := by
    rw [avg]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun x _ =>
      show |w x * smooth Q f t x| ≤ w x * ((5*((1:ℝ)/2)^k + 100*V n/M hn)*V n) by
        rw [abs_mul,abs_of_nonneg (hp x)]
        exact mul_le_mul_of_nonneg_left
          (smooth_estimate hn hm (vp hn).le (vbound hn) (rcenter hn) x ht) (hp x)) ?_)
    rw [← sum_mul,hw,one_mul]
  rw [heq,abs_mul,abs_of_nonneg (show 0 ≤ (r^t+r^(t+1))/2 by positivity)] at h
  have hh : 1/4 ≤ (r^t+r^(t+1))/2 := by linarith only [hl,pow_nonneg hr.le (t+1)]
  linarith only [h,mul_le_mul_of_nonneg_right hh (abs_nonneg (1/(1-r)-M hn))]

theorem mode_lower {m : ℝ} (hm : 2 ≤ m) (hr : 1-1/m ≤ r) {t : ℕ}
    (ht : (t:ℝ) ≤ m/2) : 1/2 ≤ r^t := by
  have hp : 0 < m := by linarith
  have hv : 1/m ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hm
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/m) by linarith) t
  have hq : (t:ℝ)/m ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  rw [← sub_eq_add_neg] at h
  refine le_trans ?_ (pow_le_pow_left₀ (by linarith : 0 ≤ 1 - 1/m) hr t)
  simp only [div_eq_mul_inv] at h hq ⊢
  linarith

#print axioms eval_mode
#print axioms eval_mean
#print axioms eig_approx
#print axioms mode_lower
end Meeting.Six
