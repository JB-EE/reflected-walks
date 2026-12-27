import MixingGap

/-!
# Period-two mixing for the concrete square torus

At time T+k the error for one walker, divided by the uniform mass, is at
most 32 exp(-4 k/T). Multiplication gives the Section 5 `Mixing` record
for the same-color pair with C = 576. No spectral assumptions are needed.
-/
noncomputable section
namespace Meeting.Torus
open ReflectedWalks.Images ReflectedWalks.UniformHits ReflectedWalks.Parity
open Finset hiding fold
variable {n : ℕ}

def origin (hn : 0 < n) : Point n := (⟨0, by omega⟩, ⟨0, by omega⟩)
def antipode (hn : 0 < n) : Point n := (⟨n, by omega⟩, ⟨n, by omega⟩)
def shade (x : Point n) : ℝ := (-1)^parity x
def checker (x : State n) : ℝ := shade x.val.1
def leading (t : ℕ) (x y : Point n) : ℝ := 1 + (-1:ℝ)^t * shade x * shade y
def spectral (t : ℕ) (x y : Point n) : ℝ := ∑ k, theta k ^ t * wave k x y

theorem shade_eq (x : Point n) : shade x = (-1 : ℝ)^x.1.val * (-1 : ℝ)^x.2.val := by
  rw [← pow_add]
  have h (m : ℕ) : (-1 : ℝ)^m = (-1 : ℝ)^(m%2) := by
    calc
      _ = (-1:ℝ)^(m%2 + 2*(m/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  exact (h _).symm

theorem leading_props (t : ℕ) (x y : Point n) :
    |leading t x y| ≤ 2 ∧ leading t x y * leading t x y = 2 * leading t x y := by
  have h : |(-1:ℝ)^t * shade x * shade y| = 1 := by simp [shade, abs_mul, abs_neg_one_pow]
  have h' := sq_abs ((-1:ℝ)^t * shade x * shade y)
  rw [h] at h'
  unfold leading
  constructor
  · exact (abs_add_le _ _).trans (by rw [h, abs_one]; norm_num)
  · nlinarith

theorem peak_zero (hn : 0 < n) (t : ℕ) (x y : Point n) :
    theta (origin hn) ^ t * wave (origin hn) x y = 1 := by
  norm_num [origin, theta, wave, axis, freq]

theorem peak_alt (hn : 0 < n) (t : ℕ) (x y : Point n) :
    theta (antipode hn) ^ t * wave (antipode hn) x y = (-1:ℝ)^t * shade x * shade y := by
  have h : Real.pi * n / n = Real.pi := mul_div_cancel_right₀ _ (by positivity)
  have e (a b : ℕ) : Real.cos (Real.pi * ((a:ℝ) - b)) =
      (-1:ℝ)^a * (-1:ℝ)^b := by
    rw [mul_sub, mul_comm Real.pi, mul_comm Real.pi, Real.cos_nat_mul_pi_sub,
      ← sub_zero ((b:ℝ) * Real.pi), Real.cos_nat_mul_pi_sub, Real.cos_zero, mul_one]
  have g : theta (antipode hn) = -1 := by norm_num [theta, antipode, freq, h]
  rw [g, shade_eq, shade_eq]
  simp only [wave, axis, antipode, freq, h, e]
  ring

theorem off_peak (hn : 0 < n) (k : Point n)
    (h : k ≠ origin hn) (g : k ≠ antipode hn) : 1 ≤ nearDist k := by
  apply le_min
  · by_contra! he
    have hz : squareDist false k = 0 := by omega
    simp [squareDist, radius, fold] at hz
    exact h (Prod.ext (Fin.ext (by simp only [origin]; omega))
      (Fin.ext (by simp only [origin]; omega)))
  · by_contra! he
    have hz : squareDist true k = 0 := by omega
    simp [squareDist, radius, fold] at hz
    exact g (Prod.ext (Fin.ext (by simp only [antipode]; omega))
      (Fin.ext (by simp only [antipode]; omega)))

theorem spectral_mix (hn : 0 < n) (t : ℕ) (x y : Point n) :
    |spectral (t + sites n) x y - leading (t + sites n) x y| ≤ 32 * ratio n ^ t := by
  let f := fun k : Point n => theta k ^ (t + sites n) * wave k x y
  let s := ((univ : Finset (Point n)).erase (origin hn)).erase (antipode hn)
  have hmem : antipode hn ∈ (univ : Finset (Point n)).erase (origin hn) := by
    simp [antipode, origin, hn.ne']
  have he : spectral (t + sites n) x y - leading (t + sites n) x y = ∑ k ∈ s, f k := by
    unfold s
    rw [sum_erase_eq_sub hmem, sum_erase_eq_sub (mem_univ _)]
    unfold f spectral leading
    rw [peak_zero, peak_alt]
    ring
  have hr := (ratio_pos n).le
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ s, Real.exp (-4) ^ nearDist k * ratio n ^ t := by
      apply sum_le_sum
      intro k hk
      simp only [s, mem_erase] at hk
      have hd : |theta k| ≤ ratio n := (theta_decay k).trans
        ((pow_le_pow_of_le_one hr (ratio_lt hn).le (off_peak hn k hk.2.1 hk.1)).trans_eq
          (pow_one _))
      unfold f
      rw [abs_mul, abs_pow]
      refine (mul_le_of_le_one_right (by positivity) (wave_bound k x y)).trans ?_
      rw [add_comm, pow_add]
      apply mul_le_mul _ (pow_le_pow_left₀ (abs_nonneg _) hd t) (by positivity) (by positivity)
      rw [← ratio_time hn, ← pow_mul, mul_comm (sites n), pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (theta_decay k) _
    _ ≤ ∑ k : Point n, Real.exp (-4) ^ nearDist k * ratio n ^ t :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (near_sum_time n) (by positivity)

theorem single_mix (hn : 0 < n) (t : ℕ) (x y : Point n) :
    |single (t + sites n) x y - unitMass n * leading (t + sites n) x y| ≤
      32 * unitMass n * ratio n ^ t := by
  rw [single_fourier, ← mul_sub, abs_mul, abs_of_nonneg (by unfold unitMass; positivity :
    0 ≤ unitMass n), mul_comm 32, mul_assoc]
  exact mul_le_mul_of_nonneg_left (spectral_mix hn _ _ _) (by unfold unitMass; positivity)

theorem two_step_mix (hn : 0 < n) (t : ℕ) (x y : Point n) (hxy : parity x = parity y) :
    |single (2*(t + sites n)) x y - 1 / ((sites n : ℝ) / 2)| ≤
      32 * unitMass n * ratio n ^ t := by
  have hp : leading (2*(t + sites n)) x y = 2 := by
    unfold leading shade
    rw [pow_mul, hxy, show (-1:ℝ)^2 = 1 by norm_num, one_pow, one_mul, ← sq, ← pow_mul,
      mul_comm (parity y), pow_mul]
    norm_num
  have h := single_mix hn (t + (t + sites n)) x y
  rw [show t + (t + sites n) + sites n = 2*(t + sites n) by omega, hp,
    show unitMass n * 2 = 1 / ((sites n : ℝ) / 2) by unfold unitMass; ring] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (ratio_pos n).le
    (ratio_lt hn).le (by omega)) (by unfold unitMass; positivity))

private theorem product_error {a b d r : ℝ} (ha : |a - d| ≤ 32*r) (hb : |b - d| ≤ 32*r)
    (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (hs : |d| ≤ 2) (hd : d * d = 2*d) :
    |a*b - 2*d| ≤ 1152*r := by
  have hp : |b| ≤ 34 := by
    have h := abs_add_le (b-d) d
    rw [sub_add_cancel] at h
    linarith
  rw [← hd, show a*b - d*d = (a-d)*b + d*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul ha hp (abs_nonneg _) (by positivity))
    (mul_le_mul hs hb (abs_nonneg _) (by norm_num))).trans_eq (by ring)

theorem uniform_mass (hn : 0 < n) (x : State n) : uniform x = 2*(unitMass n)^2 :=
  graph_mass hn (false,false) x.val.1

/-- The exact hypothesis used in Section 5, on all same-color pairs. -/
theorem pair_mixing (hn : 0 < n) :
    Mixing (transition (n := n)) uniform checker (sites n) 576
      (Real.exp (-(4 / (sites n : ℝ)))) := by
  refine ⟨fun _ => by unfold uniform; positivity, fun x => ?_, by norm_num,
    (ratio_pos n).le, ratio_lt hn, ?_⟩
  · simp [checker, shade, abs_neg_one_pow]
  intro t x y
  have he : leading (t + sites n) x.val.2 y.val.2 = leading (t + sites n) x.val.1 y.val.1 := by
    simp only [leading, shade, parity_eq x, parity_eq y]
  have hb := spectral_mix hn t x.val.2 y.val.2
  rw [he] at hb
  have h := product_error (spectral_mix hn t x.val.1 y.val.1) hb
    (pow_nonneg (ratio_pos n).le t) (pow_le_one₀ (ratio_pos n).le (ratio_lt hn).le)
    (leading_props _ _ _).1 (leading_props _ _ _).2
  rw [kernel_product, single_fourier, single_fourier, periodic, uniform_mass hn]
  change |unitMass n * spectral (t + sites n) x.val.1 y.val.1 *
    (unitMass n * spectral (t + sites n) x.val.2 y.val.2) -
    2*(unitMass n)^2 * leading (t + sites n) x.val.1 y.val.1| ≤
    576 * ratio n ^ t * (2*(unitMass n)^2)
  have bound := mul_le_mul_of_nonneg_left h (sq_nonneg (unitMass n))
  rw [← abs_of_nonneg (sq_nonneg (unitMass n))] at bound
  rw [← abs_mul, abs_of_nonneg (sq_nonneg (unitMass n))] at bound
  convert bound using 1
  · congr 1
    ring
  · ring

#print axioms spectral_mix
#print axioms single_mix
#print axioms two_step_mix
#print axioms pair_mixing

end Meeting.Torus
