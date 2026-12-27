import TransitionFourier

/-!
# Quantitative eigenvalue gaps and uniform summation

The two frequencies of modulus one are handled separately.  The remaining
modes decay according to the minimum of the two squared torus distances.
The one-dimensional Gaussian sum at time T is bounded by two geometric sums.
-/
noncomputable section
namespace Meeting.Torus
open ReflectedWalks.Images Real
open Finset hiding fold
variable {n : ℕ}

def radius (b : Bool) (n i : ℕ) := if b then n - fold n i else fold n i

def squareDist (b : Bool) (k : Point n) : ℕ :=
  (radius b n k.1.val)^2 + (radius b n k.2.val)^2

def nearDist (k : Point n) : ℕ := min (squareDist false k) (squareDist true k)

def ratio (n : ℕ) := exp (-(4 / (sites n : ℝ)))

theorem sites_pos (hn : 0 < n) : 0 < (sites n : ℝ) := by
  unfold sites
  positivity

theorem ratio_pos (n : ℕ) : 0 < ratio n := exp_pos _

theorem ratio_lt (hn : 0 < n) : ratio n < 1 :=
  exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (by norm_num) (sites_pos hn)))

theorem ratio_time (hn : 0 < n) : ratio n ^ sites n = exp (-4) := by
  rw [ratio, ← exp_nat_mul]
  congr 1
  have ht := sites_pos hn
  field_simp
  ring

private theorem angle (b : Bool) (i : Fin (2*n)) :
    cos (π * radius b n i.val / n) = if b then -cos (freq i) else cos (freq i) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := i.isLt; omega)
  have he : cos (π * fold n i.val / n) = cos (freq i) := by
    rw [fold, freq]
    rcases le_total i.val (2*n-i.val) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Nat.cast_sub i.isLt.le, ← cos_two_pi_sub (π * i.val / n)]
      congr 1
      push_cast
      field_simp
      ring
  cases b
  · exact he
  · change cos (π * ((n - fold n i.val : ℕ) : ℝ) / n) = -cos (freq i)
    rw [Nat.cast_sub (show fold n i.val ≤ n by unfold fold; omega), ← he, ← cos_pi_sub]
    congr 1
    field_simp
    ring

theorem coord_gap (b : Bool) (i : Fin (2*n)) :
    4 * ((radius b n i.val:ℝ)^2) / (sites n : ℝ) ≤
      (1 - (if b then -cos (freq i) else cos (freq i))) / 2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := i.isLt; omega)
  have h : (radius b n i.val:ℝ) ≤ n := by
    exact_mod_cast (show radius b n i.val ≤ n by unfold radius fold; split <;> omega)
  rw [← angle]
  let z := (radius b n i.val:ℝ) / n
  have hz : 0 ≤ z := by unfold z; positivity
  have hu : z ≤ 1 := (div_le_one hn).mpr h
  calc
    _ = z^2 := by
      unfold z sites
      push_cast
      field_simp
      ring
    _ ≤ sin (π/2*z)^2 := pow_le_pow_left₀ hz (le_sin_mul hz hu) 2
    _ = _ := by
      rw [sin_sq_eq_half_sub, show 2*(π/2*z) = π * radius b n i.val / n by unfold z; ring]
      ring

theorem theta_gap (k : Point n) :
    |theta k| ≤ 1 - 4 * (nearDist k : ℝ) / (sites n : ℝ) := by
  have gap (b : Bool) : 4 * (nearDist k : ℝ) / (sites n : ℝ) ≤
      1 - (if b then -theta k else theta k) := by
    have hle : nearDist k ≤ squareDist b k := by
      cases b
      · exact min_le_left _ _
      · exact min_le_right _ _
    have h₁ := coord_gap b k.1
    have h₂ := coord_gap b k.2
    apply le_trans (b := 4 * (squareDist b k : ℝ) / (sites n : ℝ))
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hle) (by norm_num)) (by positivity)
    simp only [squareDist, Nat.cast_add, Nat.cast_pow, theta]
    rw [mul_add, add_div]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at * <;> linarith
  rw [abs_le]
  have h := gap true
  have g := gap false
  simp only [↓reduceIte, Bool.false_eq_true] at h g
  constructor <;> linarith

theorem theta_decay (k : Point n) : |theta k| ≤ ratio n ^ nearDist k := by
  rw [ratio, ← exp_nat_mul]
  refine (theta_gap k).trans (le_trans ?_ (add_one_le_exp _))
  exact le_of_eq (by ring)

private theorem geom_small (m : ℕ) :
    ∑ j ∈ range m, exp (-4) ^ j ≤ 2 := by
  have h : exp (-4) ≤ 1/2 := by
    rw [exp_neg, ← one_div, one_div_le_one_div (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp 4]
  have e := geom_sum_mul (exp (-4)) m
  have p : 0 ≤ ∑ j ∈ range m, exp (-4) ^ j := sum_nonneg fun _ _ => by positivity
  nlinarith [pow_nonneg (exp_pos (-4)).le m]

theorem radius_sum (n : ℕ) (b : Bool) {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    ∑ i : Fin (2*n), q ^ (radius b n i.val)^2 ≤ 2 * ∑ j ∈ range n, q ^ j^2 := by
  let f := fun i : ℕ => q ^ (radius b n i)^2
  let g := fun i : ℕ => q ^ i^2
  change ∑ i : Fin (2*n), f i.val ≤ 2 * ∑ j ∈ range n, g j
  rw [Fin.sum_univ_eq_sum_range f, two_mul n, sum_range_add, two_mul]
  have mono {i j : ℕ} (h : j ≤ radius b n i) : f i ≤ g j :=
    pow_le_pow_of_le_one h₀ h₁ (Nat.pow_le_pow_left h 2)
  cases b
  · apply add_le_add
    · exact sum_le_sum fun i hi => mono (by simp only [mem_range] at hi; simp only [radius, fold, ↓reduceIte, Bool.false_eq_true]; omega)
    · rw [← sum_range_reflect g n]
      exact sum_le_sum fun i hi => mono (by simp only [mem_range] at hi; simp only [radius, fold, ↓reduceIte, Bool.false_eq_true]; omega)
  · apply add_le_add
    · rw [← sum_range_reflect g n]
      exact sum_le_sum fun i hi => mono (by simp only [mem_range] at hi; simp only [radius, fold, ↓reduceIte, Bool.false_eq_true]; omega)
    · exact sum_le_sum fun i hi => mono (by simp only [mem_range] at hi; simp only [radius, fold, ↓reduceIte, Bool.false_eq_true]; omega)

theorem near_sum (n : ℕ) {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    ∑ k : Point n, q ^ nearDist k ≤ 8 * (∑ j ∈ range n, q ^ j^2)^2 := by
  have ht (b : Bool) : ∑ k : Point n, q ^ squareDist b k ≤
      (2 * ∑ j ∈ range n, q ^ j^2)^2 := by
    rw [Fintype.sum_prod_type]
    simp only [squareDist, pow_add, ← mul_sum, ← sum_mul, ← sq]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg h₀ _) (radius_sum n b h₀ h₁) _
  refine le_trans (b := ∑ k : Point n, (q ^ squareDist false k + q ^ squareDist true k)) ?_ ?_
  · apply sum_le_sum
    intro k _
    unfold nearDist
    rcases min_choice (squareDist false k) (squareDist true k) with h|h <;>
      rw [h] <;> simp [pow_nonneg h₀]
  · rw [sum_add_distrib]
    exact (add_le_add (ht false) (ht true)).trans (le_of_eq (by ring))

theorem near_sum_time (n : ℕ) :
    ∑ k : Point n, exp (-4) ^ nearDist k ≤ 32 := by
  have h := (exp_pos (-4)).le
  have h' : exp (-4) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hs : ∑ j ∈ range n, exp (-4) ^ j^2 ≤ 2 := by
    refine (le_trans ?_ (geom_small n))
    exact sum_le_sum fun i _ => pow_le_pow_of_le_one h h' (by nlinarith)
  refine (near_sum n h h').trans ?_
  have e := pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg h _) hs 2
  linarith

#print axioms coord_gap
#print axioms theta_decay
#print axioms near_sum
#print axioms near_sum_time

end Meeting.Torus
