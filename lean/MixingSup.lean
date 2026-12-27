import MixingGap

/-!
# Uniform short-time upper bound

Adding the next row and column of the square costs at most
(2n+1) q^(n²). Charge this to three copies of the geometric terms
with (n-1)² < j ≤ n².  This avoids an integral comparison.
-/
noncomputable section
namespace Meeting.Torus
open ReflectedWalks.Images ReflectedWalks.Parity Real Finset
variable {n : ℕ}

theorem gauss_square {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (m : ℕ) :
    (∑ j ∈ range (m+1), q ^ j^2)^2 ≤ 3 * ∑ j ∈ range (m^2+1), q^j := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    let S := ∑ j ∈ range (m+1), q ^ j^2
    let a := q ^ (m+1)^2
    have ha : 0 ≤ a := pow_nonneg hq _
    have ha' : a ≤ 1 := pow_le_one₀ hq hu
    have hs : S ≤ (m : ℝ)+1 := by
      refine le_trans (sum_le_sum (s := range (m+1)) (fun j _ => pow_le_one₀ hq hu
        (n := j^2))) ?_
      simp
    have he : (m+1)^2+1 = m^2+1 + (2*m+1) := by ring
    have hg : (2*(m:ℝ)+1)*a ≤ ∑ j ∈ range (2*m+1), q^(m^2+1+j) := by
      have h : ∑ _ ∈ range (2*m+1), a = (2*(m:ℝ)+1)*a := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl
      rw [← h]
      refine sum_le_sum fun j hj => pow_le_pow_of_le_one hq hu ?_
      rw [mem_range] at hj
      omega
    rw [sum_range_succ _ (m+1), he, sum_range_add _ (m^2+1) (2*m+1)]
    change (S+a)^2 ≤ _
    change S^2 ≤ _ at ih
    nlinarith [mul_le_mul_of_nonneg_right hs ha, mul_le_mul_of_nonneg_right ha' ha,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ha]

theorem gaussian_total {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) (n : ℕ) :
    (∑ j ∈ range n, q ^ j^2)^2 ≤ 3 * (1-q)⁻¹ := by
  cases n with
  | zero =>
    simp only [range_zero, sum_empty, sq, mul_zero]
    have := sub_pos.mpr hu
    positivity
  | succ m =>
    refine (gauss_square hq hu.le m).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hu)]
    have e := geom_sum_mul q (m^2+1)
    linarith [pow_nonneg hq (m^2+1)]

theorem sup_spectral (t : ℕ) (x y : Point n) :
    |single t x y| ≤ unitMass n * ∑ k : Point n, (ratio n ^ t) ^ nearDist k := by
  rw [single_fourier, abs_mul, abs_of_nonneg (show 0 ≤ unitMass n by unfold unitMass; positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_))
    (by unfold unitMass; positivity)
  intro k _
  rw [abs_mul, abs_pow]
  refine (mul_le_of_le_one_right (by positivity) (wave_bound k x y)).trans ?_
  rw [← pow_mul, mul_comm t, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (theta_decay k) _

private theorem scale_sup {T t : ℝ} (hT : 4 ≤ T) (h : 1 ≤ t) (ht : t ≤ 4*T) :
    1 / T * (8 * (3 * (1 + (t*(4/T))⁻¹))) ≤ 128 / (t+1) := by
  have hT' : 0 < T := by linarith
  have h' : 0 < t := by linarith
  have he : 4*(t+1) ≤ 17*T := by linarith
  have he' : t+1 ≤ 2*t := by linarith
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right he h'.le, mul_le_mul_of_nonneg_left he' hT'.le]

theorem single_sup (hn : 0 < n) (t : ℕ) (ht : t ≤ 4*sites n) (x y : Point n) :
    |single t x y| ≤ 128/((t:ℝ)+1) := by
  by_cases h : t = 0
  · subst t
    rw [single]
    split <;> norm_num
  have hp : 0 < (t:ℝ) := by positivity
  have hs : (4:ℝ) ≤ sites n := by
    unfold sites
    have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith
  have hh : 0 < (t:ℝ)*(4/(sites n:ℝ)) := by have := sites_pos hn; positivity
  have he : ratio n ^ t = exp (-(t*(4/(sites n:ℝ)))) := by
    rw [ratio, ← exp_nat_mul, mul_neg]
  have hr : ratio n ^ t < 1 := by rw [he]; exact exp_lt_one_iff.mpr (by linarith)
  have hr' : 0 ≤ ratio n ^ t := pow_nonneg (ratio_pos n).le _
  refine (sup_spectral t x y).trans (le_trans ?_ (scale_sup hs
    (by exact_mod_cast (show 1 ≤ t by omega)) (by exact_mod_cast ht)))
  refine mul_le_mul_of_nonneg_left ((near_sum n hr' hr.le).trans ?_) (show 0 ≤ unitMass n by unfold unitMass; positivity)
  refine mul_le_mul_of_nonneg_left ((gaussian_total hr' hr n).trans ?_) (by norm_num)
  rw [he]
  exact mul_le_mul_of_nonneg_left (exp_factor hh) (by norm_num)

#print axioms gauss_square
#print axioms single_sup
end Meeting.Torus
