import VarQ
noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Four Meeting.Torus
variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

theorem q0 (x y : State n) : 0 ≤ Q x y := by
  unfold Q
  split_ifs <;> first | exact le_rfl | exact transition_pos _ _

theorem qp (x y : State n) : Q x y ≤ transition x y := by
  unfold Q
  split_ifs <;> first | exact le_rfl | exact transition_pos _ _

theorem qs (x y : State n) : Q x y = Q y x := by
  unfold Q
  split_ifs <;> first | rfl | exact transition_symm x y

omit [DecidableEq X] [Fintype X] in
theorem itadd [Fintype X] {P : X → X → ℝ} (f : X → ℝ) (t k : ℕ) :
    iter P f (t+k) = iter P (iter P f k) t := by
  induction t with
  | zero => rw [zero_add,iter]
  | succ t ht => rw [Nat.succ_add,iter,ht,iter]

omit [DecidableEq X] in
theorem itnext {P : X → X → ℝ} (f : X → ℝ) (t : ℕ) :
    iter P f (t+1) = iter P (act P f) t := itadd f t 1

theorem ks {P : X → X → ℝ} (sym : ∀ x y, P x y = P y x) (t : ℕ) (x y : X) :
    kernel P t x y = kernel P t y x := by
  induction t generalizing x y with
  | zero => simp [kernel, iter,eq_comm]
  | succ t ih =>
    unfold kernel
    rw [itnext,kernel_apply,iter,act]
    simp only [act,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
    refine sum_congr rfl fun z _ => ?_
    rw [sym z y, ih x z, mul_comm]
    rfl

theorem ki {P : X → X → ℝ} (pos : ∀ x y, 0 ≤ P x y) (t : ℕ) (x y : X) :
    0 ≤ kernel P t x y := by
  induction t generalizing x with
  | zero => simp [kernel,iter]; split <;> norm_num
  | succ t ih =>
    rw [kernel,iter,act]
    exact sum_nonneg fun z _ => mul_nonneg (pos x z) (ih z)

theorem itmono {P : X → X → ℝ} (pos : ∀ x y, 0 ≤ P x y) (t : ℕ) (x : X)
    {f g : X → ℝ} (h : ∀ z, f z ≤ g z) : iter P f t x ≤ iter P g t x := by
  rw [kernel_apply,kernel_apply P g]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (ki pos t _ _)

theorem kdom (t : ℕ) (x y : State n) : kernel Q t x y ≤ kernel transition t x y := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [kernel,iter,act]
    exact sum_le_sum fun z _ => mul_le_mul (qp x z) (ih z) (ki q0 t z y) (transition_pos _ _)

def one (X : Type) : X → ℝ := fun _ => 1

theorem punit (t : ℕ) (x : State n) : iter transition (one _) t x = 1 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [iter,act,ih,mul_one,transition_row]

theorem qunit (t : ℕ) (x : State n) : iter Q (one _) t x ≤ 1 := by
  refine le_trans ?_ (punit t x).le
  rw [kernel_apply,kernel_apply transition]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (kdom t x z) (by unfold one; norm_num)

def b (n : ℕ) := sites n * 4 + sites n

theorem bp (hn : 0 < n) : 0 < b n := by unfold b sites; positivity
theorem bc (n : ℕ) : (b n:ℝ) = 20 * (n:ℝ)^2 := by unfold b sites; push_cast; ring

theorem decay (hn : 0 < n) : (576:ℝ) * (Real.exp (-(4/(sites n:ℝ)))) ^ (sites n*4) ≤ 1/4 := by
  have he : Real.exp (-(4/(sites n:ℝ))) ^ sites n = Real.exp (-4) := ratio_time hn
  rw [pow_mul,he,Real.exp_neg]
  have h : 8 ≤ Real.exp 4 := by
    rw [show (4:ℝ) = 2+2 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp 2]
  have hj := one_div_le_one_div_of_le (by norm_num) h
  rw [one_div,one_div] at hj
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj 4)
    (by norm_num : (0:ℝ) ≤ 576)).trans (by norm_num)

theorem kmix (hn : 0 < n) {t : ℕ} (ht : b n ≤ t) (x y : State n) :
    |kernel transition t x y - periodic uniform checker t x y| ≤ (1/4) * uniform y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [b,add_right_comm]
  refine ((pair_mixing hn).entry _ _ _).trans (mul_le_mul_of_nonneg_right ?_
    ((pair_mixing hn).pos _))
  have he : Real.exp (-(4/(sites n:ℝ))) ^ sites n = Real.exp (-4) := ratio_time hn
  have hr := (pair_mixing hn).r_lt_one.le
  rw [pow_add,pow_mul,he]
  have ha := pow_le_one₀ (Real.exp_pos _).le hr (n := k)
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ha)
    (by norm_num : (0:ℝ) ≤ 576)).trans ?_
  rw [Real.exp_neg]
  have h : 8 ≤ Real.exp 4 := by
    rw [show (4:ℝ) = 2+2 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp 2]
  have hj := one_div_le_one_div_of_le (by norm_num) h
  rw [one_div,one_div] at hj
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj 4)
    (by norm_num : (0:ℝ) ≤ 576)).trans (by norm_num)

theorem ksmall (hn : 0 < n) {t : ℕ} (ht : b n ≤ t) (x y : State n) :
    kernel Q t x y ≤ 3 * uniform y := by
  have h := (abs_le.mp (kmix hn ht x y)).2
  have hu := (pair_mixing hn).pos y
  have hl := (leading_props t x.val.1 y.val.1).1
  have hx : periodic uniform checker t x y ≤ uniform y * 2 :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hl) hu
  exact (kdom t x y).trans (by linarith)

#print axioms ks
#print axioms kdom
#print axioms kmix
#print axioms ksmall
end Meeting.Six
