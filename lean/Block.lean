import Loss
noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Four Meeting.Torus
variable {n : ℕ}
open Meeting.Three
variable (hn : 0 < n)

theorem defect (hn : 0 < n) (hm0 : 0 < M hn) {m t : ℕ} (hm : b n ≤ m)
    (hm' : m ≤ b n+1) (ht : b n ≤ t) (x : State n) {f : State n → ℝ}
    {R : ℝ} (hr : 0 ≤ R) (hf : size f R) :
    |iter Q f (t+m) x - iter Q (iter transition f m) t x| ≤ 15*V n/M hn*R := by
  have hv := vp hn
  have hcol (y : State n) :
      ∑ z, kernel Q t x z * (kernel transition m z y - kernel Q m z y) ≤
        3 * uniform y * (1 - iter Q (one _) m y) := by
    rw [show 1 - iter Q (one _) m y =
      ∑ z, (kernel transition m y z - kernel Q m y z) by
        have hp := punit m y
        rw [kernel_apply] at hp
        simp only [one,mul_one] at hp
        rw [sum_sub_distrib,kernel_apply]
        simp only [one,mul_one,hp], mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [ks transition_symm m y z, ks qs m y z]
    exact mul_le_mul_of_nonneg_right (ksmall hn ht x z) (sub_nonneg.mpr (kdom _ _ _))
  rw [abs_sub_comm,itadd,kernel_apply,kernel_apply Q (iter Q f m), ← sum_sub_distrib]
  simp only [← mul_sub, kernel_apply transition f m, kernel_apply Q f m,
    ← sum_sub_distrib, ← sub_mul,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_of_mul_le_mul_left _ hm0
  rw [mul_sum]
  refine le_trans (b := ∑ y, (3 * (uniform y * |residual hn y| * |f y|) +
      12 * V n * (uniform y * |f y|))) ?_ ?_
  · refine sum_le_sum fun y _ => ?_
    have h0 : 0 ≤ ∑ z, kernel Q t x z * (kernel transition m z y - kernel Q m z y) :=
      sum_nonneg fun z _ => mul_nonneg (ki q0 _ _ _) (sub_nonneg.mpr (kdom _ _ _))
    rw [abs_mul,abs_of_nonneg h0,← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcol y) hm0.le) (abs_nonneg (f y)))
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (loss hn hm hm' y) (up y)) (abs_nonneg (f y))]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hc := cs hv.le hr (vbound hn) hf
  have ha : ∑ y, uniform y * |f y| ≤ R := mag_le hn hr hf
  rw [show M hn * (15*V n/M hn*R) = 15*V n*R by field_simp]
  linarith only [hc,mul_le_mul_of_nonneg_left ha hv.le]

theorem unmix (hn : 0 < n) {f : State n → ℝ} {R : ℝ} (hr : 0 ≤ R)
    (hf : size f R) (hc : avg uniform f = 0) {k : ℕ} (hk : 0 < k) (x : State n) :
    |smooth transition f (k*b n) x| ≤ (1/2:ℝ)^k * R := by
  let r := Real.exp (-(4/(sites n:ℝ)))
  have hp : 0 ≤ r := (pair_mixing hn).r_nonneg
  have hd := decay hn
  have h : 576*r^(k*(sites n*4)) ≤ (1/2:ℝ)^k := by
    rw [mul_comm k, pow_mul]
    refine le_trans (b := (576 * r^(sites n*4))^k) ?_
      (pow_le_pow_left₀ (by positivity) (hd.trans (by norm_num)) _)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 576) hk) (by positivity)
  have hl : k*(sites n*4) + sites n ≤ k*b n := by
    rw [b,mul_add]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hk) _
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
  rw [hj, add_right_comm]
  refine (smooth_bound ((pair_mixing hn).mode hc) _ _).trans ?_
  change 576 * magnitude uniform f * r^_ ≤ _
  rw [mul_right_comm]
  refine mul_le_mul (le_trans ?_ h) (mag_le hn hr hf)
    (sum_nonneg fun y _ => mul_nonneg (up _) (abs_nonneg _)) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp (pair_mixing hn).r_lt_one.le (Nat.le_add_right _ _)) (by norm_num)

theorem itavg (f g : State n → ℝ) (t : ℕ) (x : State n) :
    iter Q (fun y => (f y+g y)/2) t x = (iter Q f t x + iter Q g t x)/2 := by
  simp only [kernel_apply Q (fun y => (f y+g y)/2),kernel_apply Q f,kernel_apply Q g,
    ← mul_div_assoc, mul_add,← sum_div,sum_add_distrib]

#print axioms defect
#print axioms unmix
end Meeting.Six
