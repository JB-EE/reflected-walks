import Smooth
import ScalarRec
import VarTail
noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Four Meeting.Torus
variable {n : ℕ}
open Meeting.Three
variable (hn : 0 < n)
open Real Filter Meeting.Seven

def M0 (n : ℕ) := stationaryMean n * (n:ℝ)^2
def E0 (n : ℕ) := cornerMean n * (n:ℝ)^2
def S (n t : ℕ) := if hn : 0 < n then survival (cornersLaw hn) t else 0

theorem m_actual (hn : 0 < n) : M0 n = M hn := by
  rw [M0,stationaryMean,dif_pos hn,div_mul_cancel₀ _ (by positivity), M]

theorem e_actual (hn : 0 < n) : E0 n = e hn (corner hn) := by
  rw [E0,← e_cornerMean hn,div_mul_cancel₀ _ (by positivity)]

theorem s_actual (hn : 0 < n) (t : ℕ) : S n t = survival (cornersLaw hn) t := dif_pos hn

theorem s_step (hn : 0 < n) (t : ℕ) :
    iter Q (e hn) (t+1) (corner hn) = iter Q (e hn) t (corner hn) - S n t := by
  rw [s_actual hn, survival_corners, e_iter]
  rfl

theorem s_prob (hn : 0 < n) (t : ℕ) : 0 ≤ S n t ∧ S n t ≤ 1 := by
  rw [s_actual hn]
  constructor
  · exact sum_nonneg fun x _ => by split; exact le_rfl; exact (cornersLaw hn).arrival_nonneg _ _
  rw [survival_eq]
  exact sub_le_self _ (sum_nonneg fun k _ => firstTime_nonneg _ k)

theorem s_anti (hn : 0 < n) : Antitone (S n) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [s_actual hn,s_actual hn,survival_eq,survival_eq,sum_range_succ]
  linarith only [firstTime_nonneg (cornersLaw hn) (t+1)]

theorem s_one (hn : 0 < n) {t : ℕ} (ht : 0 < t) :
    iter Q (one _) t (corner hn) = S n t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [s_actual hn,survival_corners,itnext,itnext (fun y => if touch y then 0 else 1)]
  have he : act Q (one (State n)) = act Q (fun y => if touch y then 0 else 1) := by
    funext x
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : touch y
    · simp [Q,hy]
    simp [one,hy]
  rw [he]

set_option maxHeartbeats 650000 in
theorem walk_rec (hn : 0 < n) (hm : V n ≤ M0 n) (hb : M0 n ≤ (V n)^2)
    (hi : |E0 n - M0 n| ≤ V n) {k t : ℕ} (ht : (k+1)*b n + 2 ≤ t) :
    |S n t - E0 n / M0 n * (1 - 1 / M0 n)^t| ≤
      5000*(V n/M0 n)^2 + 20*((1:ℝ)/2)^k*(V n/M0 n) := by
  rw [m_actual hn] at hm hb hi ⊢
  rw [e_actual hn] at hi ⊢
  have hmv : (b n:ℝ) ≤ V n := by
    rw [bc,V]
    linarith only [sq_nonneg (n:ℝ)]
  have hv : 2 ≤ V n := by
    have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold V
    nlinarith
  refine recurrence (E := fun i => iter Q (e hn) i (corner hn)) (S := S n) (bp hn) hmv (by linarith only [hv]) hm (hv.trans hm)
    (s_prob hn) (s_anti hn) (s_step hn) hi ?_ ?_ hb k t ht
  · have a := iter_small (le_refl (b n)) hn (vp hn).le (vbound hn) (corner hn)
    rw [res_iter,s_one hn (bp hn)] at a
    exact a
  intro j l h
  have hl := (bp hn).trans_le ((Nat.le_mul_of_pos_left _ (Nat.succ_pos j)).trans h)
  have a := smooth_estimate hn ((vp hn).trans_le hm) (vp hn).le (vbound hn) (rcenter hn)
    (corner hn) h
  rw [smooth,res_iter,res_iter,s_one hn hl,s_one hn (Nat.succ_pos _)] at a
  rw [show ∀ u v w z : ℝ, (u+v)/2-M hn*((w+z)/2)=(u-M hn*w+(v-M hn*z))/2 by intros; ring]
  exact a

#print axioms s_prob
#print axioms s_anti
#print axioms walk_rec
end Meeting.Six
