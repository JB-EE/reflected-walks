import Basics
import VarBound
noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Four Meeting.Torus
variable {n : ℕ}
open Meeting.Three
variable (hn : 0 < n)

def V (n : ℕ) : ℝ := 1000 * (n:ℝ)^2
def M (_hn : 0 < n) : ℝ := mean (stationaryLaw _hn)
def residual (hn : 0 < n) (x : State n) := e hn x - M hn
def size (f : State n → ℝ) (R : ℝ) := ∑ x, uniform x * (f x)^2 ≤ R^2

theorem up (x : State n) : 0 ≤ uniform x := by unfold uniform; positivity
theorem vp (hn : 0 < n) : 0 < V n := by unfold V; positivity

theorem vbound (hn : 0 < n) : size (residual hn) (V n) := by
  refine (e_variance hn).trans ?_
  unfold V
  nlinarith [show (0:ℝ) ≤ (n:ℝ)^4 by positivity]

theorem rcenter (hn : 0 < n) : avg uniform (residual hn) = 0 := by
  simp only [avg,residual,mul_sub,sum_sub_distrib,e_uniform,← sum_mul,uniform_unit hn,one_mul,M,sub_self]

theorem cs {f g : State n → ℝ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : size f A) (hg : size g B) : ∑ x, uniform x * |f x| * |g x| ≤ A*B := by
  have eq (x : State n) (a b : ℝ) :
      Real.sqrt (uniform x) * |a| * (Real.sqrt (uniform x) * |b|) =
        uniform x * |a| * |b| := by
    rw [mul_mul_mul_comm,← sq, Real.sq_sqrt (up x),mul_assoc]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (uniform x)*|f x|)
    (fun x => Real.sqrt (uniform x)*|g x|)
  simp only [eq,mul_pow,Real.sq_sqrt (up _),sq_abs] at h
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [mul_pow]
  exact h.trans (mul_le_mul hf hg (sum_nonneg fun x _ => mul_nonneg (up x) (sq_nonneg _)) (sq_nonneg _))

theorem mag_le (hn : 0 < n) {f : State n → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (hf : size f A) : magnitude uniform f ≤ A := by
  have hi : size (one (State n)) 1 := by simp [size,one,uniform_unit hn]
  simpa [one,magnitude] using cs zero_le_one ha hi hf

theorem size_le (hn : 0 < n) {f : State n → ℝ} {A : ℝ}
    (hf : ∀ x, |f x| ≤ A) : size f A := by
  calc
    _ ≤ ∑ x : State n, uniform x * A^2 :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_left₀ (abs_nonneg (f x)) (hf x) 2) (up x)
    _ = _ := by rw [← sum_mul,uniform_unit hn,one_mul]

theorem iter_small {t : ℕ} (ht : b n ≤ t) (hn : 0 < n) {f : State n → ℝ}
    {A : ℝ} (ha : 0 ≤ A) (hf : size f A) (x : State n) : |iter Q f t x| ≤ 3*A := by
  rw [kernel_apply]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (mag_le hn ha hf) (by norm_num : (0:ℝ) ≤ 3)))
  rw [magnitude,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [abs_mul,abs_of_nonneg (ki q0 _ _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ksmall hn ht x y) (abs_nonneg _)

def live (x : State n) : ℝ := if touch x then 0 else 1

theorem e_step (hn : 0 < n) (x : State n) : act Q (e hn) x = e hn x - live x := by
  have hz (y : State n) (hy : touch y) : e hn y = 0 := by rw [e_poisson,if_pos hy]
  by_cases hx : touch x
  · simp [act,Q,hx,hz x hx,live]
  have h : act Q (e hn) x = ∑ y, transition x y * e hn y := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : touch y
    · simp [hz y hy]
    simp [Q,hx,hy]
  have he := e_poisson hn x
  rw [if_neg hx] at he
  rw [h,live,if_neg hx]
  linarith

theorem e_iter (hn : 0 < n) (x : State n) (t : ℕ) :
    iter Q (e hn) (t+1) x = iter Q (e hn) t x - iter Q live t x := by
  rw [itnext,kernel_apply,kernel_apply Q (e hn),kernel_apply Q live]
  simp only [e_step, mul_sub, sum_sub_distrib]

theorem e_before (hn : 0 < n) (x : State n) (t : ℕ) :
    e hn x ≤ (t:ℝ) + iter Q (e hn) t x := by
  induction t with
  | zero => simp [iter]
  | succ t ih =>
    have hl : iter Q live t x ≤ 1 :=
      (itmono q0 t x (g := one _) (fun y => by unfold live one; split <;> norm_num)).trans (qunit t x)
    rw [e_iter, Nat.cast_succ]
    linarith

theorem res_iter (hn : 0 < n) (x : State n) (t : ℕ) :
    iter Q (residual hn) t x = iter Q (e hn) t x - M hn * iter Q (one _) t x := by
  simp only [kernel_apply Q (residual hn),kernel_apply Q (e hn),kernel_apply Q (one _), residual,
    one, mul_sub, sum_sub_distrib,mul_one,← sum_mul,mul_comm (M hn)]

theorem loss (hn : 0 < n) {m : ℕ} (hm : b n ≤ m) (hm' : m ≤ b n + 1) (x : State n) :
    M hn * (1 - iter Q (one _) m x) ≤ |residual hn x| + 4*V n := by
  have h := (abs_le.mp (iter_small hm hn (vp hn).le (vbound hn) x)).2
  rw [res_iter] at h
  have hv : (m:ℝ) ≤ V n := by
    have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h' : (m:ℝ) ≤ (b n:ℝ)+1 := by exact_mod_cast hm'
    rw [bc] at h'
    unfold V
    nlinarith
  have h' := neg_le_abs (residual hn x)
  unfold residual at h' ⊢
  linarith only [e_before hn x m,h,hv,h']

#print axioms e_iter
#print axioms loss
end Meeting.Six
