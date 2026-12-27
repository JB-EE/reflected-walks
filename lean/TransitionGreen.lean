import Mixing
import Base4

/-!
# The two-step Green series and the one-step Fourier coefficients

For matching parity the odd transition vanishes. Adding this zero term at
time 2t+1 to the even term makes each nonexceptional mode a geometric
series with numerator 1+θ. This leaves 1/(1-θ) after summation. The
coefficient of the omitted alternating mode is exactly 1/(2 L²).
-/
noncomputable section
namespace Meeting.Torus
open ReflectedWalks.Images ReflectedWalks.Projection ReflectedWalks.UniformHits
open Real Finset
variable {n : ℕ}

theorem forbidden_parity (t : ℕ) (x y : Point n) (h : (parity x + t)%2 ≠ parity y) :
    single t x y = 0 := by
  induction t generalizing x with
  | zero =>
    have he : x ≠ y := by
      intro he
      apply h
      simp [he, parity]
    rw [single, if_neg he]
  | succ t ih =>
    have hz (d : Dir) : single t (torusStep x d) y = 0 := by
      apply ih
      rw [step_parity]
      have hu : parity x < 2 := Nat.mod_lt _ (by decide)
      omega
    rw [single, hz, hz, hz, hz]
    norm_num

theorem odd_zero (x y : Point n) (h : parity x = parity y) (t : ℕ) :
    single (2*t+1) x y = 0 := by
  apply forbidden_parity
  omega

theorem coeff_theta (k : Point n) :
    Four.coeff k.1 k.2 = unitMass n / (1-theta k) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := k.1.isLt; omega)
  have half (i : Fin (2*n)) :
      sin (π * i.val / ((2*n:ℕ):ℝ))^2 = 1/2 - cos (freq i)/2 := by
    rw [sin_sq_eq_half_sub, show 2*(π * i.val / ((2*n:ℕ):ℝ)) = freq i by
      unfold freq; push_cast; field_simp; ring]
  rw [Four.coeff, half, half, unitMass, sites, Nat.cast_pow, div_div,
    theta]
  ring_nf

def ordinaryModes (hn : 0 < n) :=
  ((univ : Finset (Point n)).erase (origin hn)).erase (antipode hn)

theorem ordinary_strict (hn : 0 < n) (k : Point n) (hk : k ∈ ordinaryModes hn) :
    |theta k| < 1 := by
  simp only [ordinaryModes, mem_erase] at hk
  exact (theta_decay k).trans_lt
    ((pow_le_pow_of_le_one (ratio_pos n).le (ratio_lt hn).le
      (off_peak hn k hk.2.1 hk.1)).trans_lt (by rw [pow_one]; exact ratio_lt hn))

private theorem remove_peaks (hn : 0 < n) (f : Point n → ℝ) :
    ∑ k ∈ ordinaryModes hn, f k = ∑ k, f k - f (origin hn) - f (antipode hn) := by
  have h : antipode hn ∈ (univ : Finset (Point n)).erase (origin hn) := by
    simp [antipode, origin, hn.ne']
  rw [ordinaryModes, sum_erase_eq_sub h, sum_erase_eq_sub (mem_univ _)]

private theorem same_sign (x y : Point n) (h : parity x = parity y) : shade x * shade y = 1 := by
  rw [shade, shade, h, ← sq, ← pow_mul, mul_comm (parity y), pow_mul]
  norm_num

theorem centered_single (hn : 0 < n) (x y : Point n) (h : parity x = parity y) (t : ℕ) :
    single t x y - unitMass n * (1 + (-1:ℝ)^t) =
      ∑ k ∈ ordinaryModes hn, unitMass n * (theta k ^ t * wave k x y) := by
  rw [← mul_sum, remove_peaks, peak_zero, peak_alt, mul_assoc _ (shade x), same_sign x y h,
    single_fourier]
  ring

def greenTerm (x y k : Point n) (t : ℕ) :=
  (theta k ^ 2)^t * (unitMass n * ((1 + theta k) * wave k x y))

theorem centered_even (hn : 0 < n) (x y : Point n) (h : parity x = parity y) (t : ℕ) :
    single (2*t) x y - 2 * unitMass n =
      ∑ k ∈ ordinaryModes hn, greenTerm x y k t := by
  have he := congrArg₂ (· + ·) (centered_single hn x y h (2*t)) (centered_single hn x y h (2*t+1))
  dsimp only at he
  rw [odd_zero x y h t, pow_succ (-1:ℝ), pow_mul (-1:ℝ), ← sum_add_distrib] at he
  refine (Eq.trans ?_ he).trans (sum_congr rfl ?_)
  · norm_num
    ring
  · intro k _
    rw [greenTerm, pow_succ, pow_mul]
    ring

theorem greenTerm_sum (hn : 0 < n) (x y k : Point n) (hk : k ∈ ordinaryModes hn) :
    HasSum (greenTerm x y k) (Four.coeff k.1 k.2 * wave k x y) := by
  have hl := ordinary_strict hn k hk
  have hs : theta k^2 < 1 := by
    rw [← sq_abs]
    exact pow_lt_one₀ (abs_nonneg _) hl (by decide)
  have hf := (hasSum_geometric_of_lt_one (sq_nonneg _) hs).mul_right
    (unitMass n * ((1 + theta k) * wave k x y))
  rw [coeff_theta]
  have h₁ : 0 < 1-theta k := by linarith [(abs_lt.mp hl).2]
  have h₂ : 0 < 1+theta k := by linarith [(abs_lt.mp hl).1]
  have eq : (1 - theta k^2)⁻¹ * (unitMass n * ((1 + theta k) * wave k x y)) =
      unitMass n / (1-theta k) * wave k x y := by
    rw [show 1-theta k^2 = (1-theta k)*(1+theta k) by ring]
    field_simp
    ring
  rw [eq] at hf
  exact hf

theorem reduced_coeff_sum (hn : 0 < n) (x y : Point n) (h : parity x = parity y) :
    (∑ k ∈ ordinaryModes hn, Four.coeff k.1 k.2 * wave k x y) =
      (∑ k : Point n, Four.coeff k.1 k.2 * wave k x y) - 1/(2*(sites n:ℝ)) := by
  have hz : Four.coeff (origin hn).1 (origin hn).2 = 0 := by
    simp [Four.coeff, origin]
  have hc : Four.coeff (antipode hn).1 (antipode hn).2 = 1/(2*(sites n:ℝ)) := by
    rw [coeff_theta, show theta (antipode hn) = -1 by
      norm_num [theta, freq, antipode, mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)]]
    unfold unitMass
    ring
  have hw : wave (antipode hn) x y = 1 := by
    have he := peak_alt hn 0 x y
    rwa [pow_zero, one_mul, pow_zero, one_mul, same_sign x y h] at he
  rw [remove_peaks, hz, hc, hw, zero_mul, sub_zero, mul_one]

/-- The centered two-step Green series agrees with the nonconstant
single-step Fourier expression after subtracting its alternating term. -/
theorem green_hasSum (hn : 0 < n) (x y : Point n) (h : parity x = parity y) :
    HasSum (fun t => single (2*t) x y - 2*unitMass n)
      ((∑ k : Point n, Four.coeff k.1 k.2 * wave k x y) - 1/(2*(sites n:ℝ))) := by
  rw [← reduced_coeff_sum hn x y h]
  simp only [centered_even hn x y h]
  exact hasSum_sum (f := fun k => greenTerm x y k) (fun k hk => greenTerm_sum hn x y k hk)

#print axioms forbidden_parity
#print axioms centered_even
#print axioms coeff_theta
#print axioms greenTerm_sum
#print axioms reduced_coeff_sum
#print axioms green_hasSum

end Meeting.Torus
