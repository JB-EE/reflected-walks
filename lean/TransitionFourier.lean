import TransitionWalk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A real Fourier expansion of the ordinary walk

The product of two cosines suffices for the point mass at a prescribed
target. The one-dimensional inversion formula follows by telescoping adjacent
sines. Shifts are computed on `Fin (2*n)`, including both wraparound cases.
-/
noncomputable section
namespace Meeting.Torus
open ReflectedWalks.Images ReflectedWalks.Projection
open Real Finset
variable {n : ℕ}

def freq (i : Fin (2*n)) : ℝ := π * i.val / n

def axis (k x y : Fin (2*n)) : ℝ := cos (freq k * ((x.val : ℝ) - y.val))

def wave (k x y : Point n) : ℝ := axis k.1 x.1 y.1 * axis k.2 x.2 y.2

def theta (k : Point n) : ℝ := (cos (freq k.1) + cos (freq k.2)) / 2

theorem wave_bound (k x y : Point n) : |wave k x y| ≤ 1 := by
  rw [wave, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _)

private theorem cosine_sum (N : ℕ) {w : ℝ} (h₀ : 0 < w) (h₁ : w < 2 * π)
    (hw : ∃ m : ℕ, (N : ℝ) * w = m * (2 * π)) :
    ∑ k ∈ range N, cos ((k : ℝ) * w) = 0 := by
  obtain ⟨m, hm⟩ := hw
  let f := fun k : ℕ => sin (-w/2 + k*w)
  have eq (k : ℕ) : 2 * sin (w/2) * cos ((k : ℝ)*w) = f (k+1) - f k := by
    simp only [f, Nat.cast_add, Nat.cast_one, sin_sub_sin]
    ring_nf
  have hn : f N = f 0 := by simp [f, hm, sin_add_nat_mul_two_pi]
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < w/2 by linarith) (by linarith)
  apply mul_left_cancel₀ (show 2 * sin (w/2) ≠ 0 by positivity)
  rw [mul_sum, sum_congr rfl (fun k _ => eq k), sum_range_sub, hn, sub_self, mul_zero]

private theorem axis_sum_lt (x y : Fin (2*n)) (h : y.val < x.val) :
    ∑ k, axis k x y = 0 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let w := π * ((x.val:ℝ) - y.val) / n
  have hd : (y.val:ℝ) < x.val := by exact_mod_cast h
  have ht : (x.val:ℝ) < 2*n := by exact_mod_cast x.isLt
  have hw : 0 < w := div_pos (mul_pos pi_pos (sub_pos.mpr hd)) hn
  have hu : w < 2 * π := by
    apply (div_lt_iff₀ hn).mpr
    nlinarith [mul_pos pi_pos (show 0 < 2*(n:ℝ) - (x.val - (y.val:ℝ)) by
      linarith [Nat.cast_nonneg (α := ℝ) y.val])]
  have hh : ((2*n:ℕ):ℝ) * w = ((x.val-y.val : ℕ):ℝ) * (2*π) := by
    rw [Nat.cast_sub h.le]
    unfold w
    push_cast
    field_simp
    ring
  have e (k : Fin (2*n)) : axis k x y = cos ((k.val : ℝ)*w) := by
    unfold axis freq w
    congr 1
    ring
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => cos ((i:ℝ)*w)), cosine_sum _ hw hu ⟨_, hh⟩]

theorem axis_sum (x y : Fin (2*n)) :
    ∑ k, axis k x y = if x = y then ((2*n:ℕ):ℝ) else 0 := by
  split
  next h => simp [axis, h]
  next h =>
    rcases lt_or_gt_of_ne (mt Fin.ext h) with hl|hl
    · have sym (k : Fin (2*n)) : axis k x y = axis k y x := by
        rw [axis, axis, ← cos_neg, ← mul_neg, neg_sub]
      simp only [sym]
      exact axis_sum_lt _ _ hl
    · exact axis_sum_lt _ _ hl

private theorem axis_step (k x y : Fin (2*n)) :
    axis k (prev x) y + axis k (nextCoord x) y = 2 * cos (freq k) * axis k x y := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := x.isLt; omega)
  have hp : (2*n:ℝ) * freq k = (k.val : ℝ) * (2 * π) := by
    unfold freq
    field_simp
    ring
  let a := freq k * ((x.val:ℝ) - y.val)
  have left : axis k (prev x) y = cos (a - freq k) := by
    simp only [axis, prev, a]
    split
    next h =>
      rw [← cos_add_nat_mul_two_pi (freq k * _ - _) k.val, ← hp]
      congr 1
      rw [h, Nat.cast_sub (by omega : 1 ≤ 2*n)]
      push_cast
      ring
    next h =>
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ x.val), Nat.cast_one]
      ring
  have right : axis k (nextCoord x) y = cos (a + freq k) := by
    simp only [axis, nextCoord, a]
    split
    next h =>
      rw [← cos_sub_nat_mul_two_pi (freq k * _ + _) k.val, ← hp]
      congr 1
      have e : (x.val:ℝ) + 1 = 2*n := by exact_mod_cast h
      rw [← e, Nat.cast_zero]
      ring
    next =>
      congr 1
      push_cast
      ring
  rw [left, right, axis, cos_sub, cos_add]
  unfold a
  ring

theorem wave_step (k x y : Point n) :
    (wave k (torusStep x .west) y + wave k (torusStep x .east) y +
      wave k (torusStep x .south) y + wave k (torusStep x .north) y) / 4 =
        theta k * wave k x y := by
  simp only [torusStep, wave, theta]
  rw [← add_mul, axis_step, add_assoc, ← mul_add, axis_step]
  ring

theorem wave_sum (x y : Point n) :
    ∑ k, wave k x y = if x = y then (sites n:ℝ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [wave, ← mul_sum, ← sum_mul, axis_sum, Prod.ext_iff, sites, Nat.cast_pow]
  by_cases h : x.1 = y.1 <;> by_cases j : x.2 = y.2 <;> simp [h, j, sq]

theorem single_fourier (t : ℕ) (x y : Point n) :
    single t x y = unitMass n * ∑ k, theta k ^ t * wave k x y := by
  induction t generalizing x with
  | zero =>
    simp only [single, pow_zero, one_mul, wave_sum]
    split
    · rw [mul_comm]
      exact (scaling (by have := x.1.isLt; omega)).symm
    · rw [mul_zero]
  | succ t ih =>
    rw [single]
    simp only [ih, ← mul_add, ← sum_add_distrib]
    rw [mul_div_assoc, sum_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [mul_div_assoc, wave_step, pow_succ, mul_assoc]

#print axioms axis_sum
#print axioms wave_step
#print axioms single_fourier

end Meeting.Torus
