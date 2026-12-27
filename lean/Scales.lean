import Square

/-!
# Constants uniform in the side length

The centered two-step tail decays with ratio exp(-η/T) and initial
amplitude at most A/T. Its contribution to the error stays bounded.
-/
noncomputable section
namespace Meeting
open ReflectedWalks.Images ReflectedWalks.Parity

theorem tail_scale {T : ℕ} (ht : 0 < T) {c η A : ℝ} (hc : 0 ≤ c)
    (he : 0 < η) (ha : (T : ℝ) * c ≤ A) :
    c / (1 - Real.exp (-(η / (T:ℝ)))) ≤ A * (1 + η⁻¹) := by
  have t1 : (1:ℝ) ≤ T := by exact_mod_cast ht
  have h := exp_factor (div_pos he (by positivity : (0:ℝ) < T))
  rw [inv_div, div_eq_mul_inv (T:ℝ)] at h
  rw [div_eq_mul_inv]
  calc
    _ ≤ c * (1 + T * η⁻¹) := mul_le_mul_of_nonneg_left h hc
    _ ≤ ((T:ℝ) * c) * (1 + η⁻¹) := by linarith [mul_le_mul_of_nonneg_right t1 hc]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)

theorem modulus_l1 {A : Type} [Fintype A] (f : A → ℝ) (u R : ℝ)
    (hr : 0 ≤ R) (card : (Fintype.card A:ℝ) * u = 1)
    (hs : u * ∑ a, (f a)^2 ≤ R^2) :
    u * ∑ a, |f a| ≤ R := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : A => (1:ℝ))
    (fun a => |f a|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sq_abs] at e
  have q : (u * ∑ a, |f a|)^2 ≤ R^2 := by
    rw [mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left e (sq_nonneg u))
    calc
      _ = (Fintype.card A * u) * (u * ∑ a, (f a)^2) := by ring
      _ ≤ _ := by rw [card, one_mul]; exact hs
  nlinarith

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
  {h : Hit X (Point n)} {m : Window h} (s : System m)

/-- Lemma 3 with a coefficient independent of T if the inputs are uniform. -/
theorem System.uniform_rate (b : X → Point n) (G : ℕ → ℕ → ℝ)
    (p : ℕ → ℕ → ℕ → ℝ) (N c η A M K k : ℝ)
    (walk : m.TwoStep b G p N c (Real.exp (-(η / (m.T:ℝ)))))
    (hc0 : 0 ≤ c) (hη : 0 < η) (ha : (m.T:ℝ)*c ≤ A)
    (meet : ∀ x, s.hit x → project (h.a x) = project (b x))
    (hk : 0 ≤ K) (hs : s.StartBound K)
    (size : m.T = (2*n)^2)
    (hc : ∀ a, m.g a = trace G a - h.u * ∑ z : Point n, trace G z)
    (hm : h.u * ∑ a : Point n, (trace G a)^2 ≤ M)
    (hn : 1 < n) (hk' : 0 < k) (growth : k * Real.log n ≤ G 0 0) :
    |avg h.w (fun x => trace G (h.a x)) - h.u * ∑ a : Point n, trace G a| ≤
      s.budget (1+M) K (4*(A*(1+η⁻¹))) (2*M) / (k * Real.log n) := by
  have e := s.lemma3 b G p N c _ M K k walk meet hk hs size hc hm hn hk' growth
  have hnr : (1:ℝ) < n := by exact_mod_cast hn
  apply e.trans
  apply div_le_div_of_nonneg_right _ (mul_pos hk' (Real.log_pos hnr)).le
  unfold budget
  apply add_le_add le_rfl
  have hp := div_nonneg hc0 (sub_nonneg.mpr walk.r_lt_one.le)
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hp)
    (mul_le_mul_of_nonneg_left (tail_scale m.time hc0 hη ha) (by norm_num)) 2

#print axioms tail_scale
#print axioms modulus_l1
#print axioms System.uniform_rate
end Meeting
