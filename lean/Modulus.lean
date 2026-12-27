import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fourth-moment estimate for Section 5

Two applications of finite Cauchy–Schwarz control the mean at each time.
A polynomial inequality bounds the time sum by a telescoping difference.
-/

namespace Meeting

/-- The fourth root of the fraction of the time horizon elapsed. -/
noncomputable def radius (T t : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt ((t : ℝ) / (T : ℝ)))

private theorem weighted_sq {A : Type} [Fintype A] (p r : A → ℝ)
    (hp : ∀ z, 0 ≤ p z) (mass : ∑ z, p z = 1) :
    (∑ z, p z * r z) ^ 2 ≤ ∑ z, p z * (r z) ^ 2 := by
  calc
    _ ≤ (∑ z, p z) * ∑ z, p z * (r z) ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
      · exact fun z _ => hp z
      · exact fun z _ => mul_nonneg (hp z) (sq_nonneg _)
      · intro z _
        ring
    _ = _ := by rw [mass, one_mul]

/-- A fourth-moment bound for a probability mass function controls the
mean. The observable itself may take negative values. -/
theorem radial_moment {A : Type} [Fintype A] {T t : ℕ} (p r : A → ℝ)
    (hp : ∀ z, 0 ≤ p z) (mass : ∑ z, p z = 1)
    (m : ∑ z, p z * (r z) ^ 4 ≤ (t : ℝ) / (T : ℝ)) :
    ∑ z, p z * r z ≤ radius T t := by
  apply Real.le_sqrt_of_sq_le
  refine (weighted_sq p r hp mass).trans (Real.le_sqrt_of_sq_le ?_)
  refine (weighted_sq p (fun z => r z ^ 2) hp mass).trans ?_
  simpa only [← pow_mul] using m

private theorem radius_fourth (T t : ℕ) :
    radius T t ^ 4 = (t : ℝ) / (T : ℝ) := by
  unfold radius
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

private theorem fourth_increment {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (b ^ 4 - a ^ 4) ≤ 4 * (b - a) * b ^ 4 := by
  apply sub_nonneg.mp
  rw [show 4 * (b - a) * b ^ 4 - a * (b ^ 4 - a ^ 4) =
    (b - a) ^ 2 * (a ^ 3 + 2 * a ^ 2 * b + 3 * a * b ^ 2 + 4 * b ^ 3) by ring]
  positivity

private theorem radius_step {T : ℕ} (hT : 0 < T) (t : ℕ) :
    radius T t / ((t : ℝ) + 1) ≤ 4 * (radius T (t + 1) - radius T t) := by
  have h := fourth_increment (a := radius T t) (b := radius T (t + 1))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [radius_fourth, radius_fourth, Nat.cast_add, Nat.cast_one, ← sub_div,
    add_sub_cancel_left, ← mul_div_assoc, mul_one, ← mul_div_assoc] at h
  exact (div_le_iff₀ (by positivity)).mpr
    ((div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < T)).mp h)

/-- The harmonic weight times the fourth-root radius sums to at most
four, uniformly over all positive integer horizons. -/
theorem radial_sum (T : ℕ) (hT : 0 < T) :
    ∑ t ∈ Finset.range T, radius T t / ((t : ℝ) + 1) ≤ 4 := by
  calc
    _ ≤ ∑ t ∈ Finset.range T, 4 * (radius T (t + 1) - radius T t) :=
      Finset.sum_le_sum fun t _ => radius_step hT t
    _ = 4 * (radius T T - radius T 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ = 4 := by
      have h : (T : ℝ) ≠ 0 := by positivity
      simp [radius, div_self h]

#print axioms radial_moment
#print axioms radial_sum

end Meeting
