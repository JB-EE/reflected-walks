import Block
noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Four Meeting.Torus
variable {n : ℕ}
open Meeting.Three
variable (hn : 0 < n)

/-- Replace the last j blocks by unrestricted evolution. Averaging adjacent
times cancels the parity oscillation before geometric mixing is used. -/
theorem compare_blocks (hn : 0 < n) (hm : 0 < M hn)
    {f : State n → ℝ} {R : ℝ} (hr : 0 ≤ R) (hf : size f R) (hc : avg uniform f = 0)
    (x : State n) (j : ℕ) {t : ℕ} (ht : b n ≤ t) :
    |smooth Q f (t + (j+1)*b n) x - iter Q (smooth transition f ((j+1)*b n)) t x| ≤
      (2-(1/2:ℝ)^j) * (15*V n/M hn*R) := by
  induction j generalizing t with
  | zero =>
    simp only [zero_add,one_mul,pow_zero]
    unfold smooth
    rw [itavg]
    have a := abs_le.mp (defect hn hm (le_refl (b n)) (Nat.le_succ _) ht x hr hf)
    have d := abs_le.mp (defect hn hm (Nat.le_succ (b n)) le_rfl ht x hr hf)
    simp only [Nat.succ_eq_add_one, ← Nat.add_assoc] at d
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,d.1,d.2]
  | succ j ih =>
    let g := smooth transition f ((j+1)*b n)
    have hj : size g ((1/2:ℝ)^(j+1)*R) :=
      size_le hn (unmix hn hr hf hc (Nat.succ_pos j))
    have h := ih (show b n ≤ t+b n by omega)
    have a := defect hn hm (le_refl (b n)) (Nat.le_succ _) ht x (by positivity) hj
    have he : smooth transition f ((j+1+1)*b n) = iter transition g (b n) := by
      funext z
      rw [show (j+1+1)*b n = b n + (j+1)*b n by ring,smooth, Nat.add_assoc (b n) ((j+1)*b n) 1,
        itadd f (b n), itadd f (b n) (_+1)]
      have av (u v : State n → ℝ) : iter transition (fun w => (u w+v w)/2) (b n) z =
          (iter transition u (b n) z + iter transition v (b n) z)/2 := by
        rw [kernel_apply, kernel_apply transition u, kernel_apply transition v]
        simp only [← mul_div_assoc, mul_add,← sum_div,sum_add_distrib]
      exact (av _ _).symm
    rw [he, show t + (j+1+1)*b n = t + b n + (j+1)*b n by rw [Nat.succ_mul]; omega]
    refine (abs_sub_le _ (iter Q g (t+b n) x) _).trans ((add_le_add h a).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem smooth_estimate (hn : 0 < n) (hm : 0 < M hn)
    {f : State n → ℝ} {R : ℝ} (hr : 0 ≤ R) (hf : size f R) (hc : avg uniform f = 0)
    (x : State n) {k t : ℕ} (ht : (k+1)*b n ≤ t) :
    |smooth Q f t x| ≤ (5*((1:ℝ)/2)^k + 100*V n/M hn)*R := by
  have hv := vp hn
  have hd : 0 ≤ 100*V n/M hn*R := by positivity
  cases k with
  | zero =>
    simp only [zero_add,one_mul] at ht
    have a := abs_le.mp (iter_small ht hn hr hf x)
    have d := abs_le.mp (iter_small (ht.trans (Nat.le_succ _)) hn hr hf x)
    rw [pow_zero,smooth,abs_le]
    constructor <;> linarith only [a.1,a.2,d.1,d.2,hd,hr]
  | succ j =>
    rw [Nat.succ_mul] at ht
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm _ (b n), add_right_comm]
    have ht' : b n ≤ b n+s := by omega
    have h := compare_blocks hn hm hr hf hc x j ht'
    have a := iter_small ht' hn (show 0 ≤ (1/2:ℝ)^(j+1)*R by positivity)
      (size_le hn (unmix hn hr hf hc (Nat.succ_pos j))) x
    have hh := (abs_sub_le (smooth Q f (b n+s+(j+1)*b n) x)
      (iter Q (smooth transition f ((j+1)*b n)) (b n+s) x) 0)
    rw [sub_zero,sub_zero] at hh
    refine hh.trans ?_
    exact (add_le_add h a).trans (by
      have hx : 0 ≤ (1/2:ℝ)^j * (15*V n/M hn*R) := by positivity
      have hy : 0 ≤ (1/2:ℝ)^(j+1) * R := by positivity
      simp only [div_eq_mul_inv] at hx hy hd ⊢
      linarith only [hx,hy,hd])

#print axioms compare_blocks
#print axioms smooth_estimate
end Meeting.Six
