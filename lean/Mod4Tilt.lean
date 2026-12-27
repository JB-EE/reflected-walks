import Mod4Moment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Exponential moments of torus displacements

The product of two hyperbolic cosines is a positive supersolution for
the one-step operator after dividing by cosh(s). At a wraparound point
the inward step only lowers the value. This avoids lifting excursions
outside the fundamental square.
-/
noncomputable section
namespace Meeting.Four
open Real ReflectedWalks.Images ReflectedWalks.Projection ReflectedWalks.UniformHits
open Meeting.Torus
open Finset hiding fold
variable {n : ℕ}

private theorem fold_cosh (s : ℝ) (i : Fin (2*n)) :
    cosh (s*freq (prev i)) + cosh (s*freq (nextCoord i)) ≤
      2 * cosh s * cosh (s*freq i) := by
  have aux (m : ℕ) : cosh (s*dec m) + cosh (s*inc n m) ≤ 2*cosh s*cosh (s*m) := by
    have hd : cosh (s*dec m) = cosh (s*m-s) := by
      unfold dec
      split
      next h => simp [h]
      next => rw [Nat.cast_sub (by omega), Nat.cast_one, mul_sub, mul_one]
    have hi : cosh (s*inc n m) ≤ cosh (s*m+s) := by
      rw [cosh_le_cosh]
      have he : (inc n m:ℝ) ≤ m+1 := by
        exact_mod_cast (show inc n m ≤ m+1 by unfold inc; split <;> omega)
      rw [show s*m+s = s*(m+1) by ring, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (inc n m)), abs_of_nonneg (by positivity : (0:ℝ) ≤ m+1)]
      exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
    rw [hd]
    exact (add_le_add le_rfl hi).trans_eq (by rw [cosh_sub, cosh_add]; ring)
  have h := fold_steps i
  dsimp only at h
  change cosh (s*fold n (prev i).val) + cosh (s*fold n (nextCoord i).val) ≤
    2*cosh s*cosh (s*fold n i.val)
  split at h <;> obtain ⟨hl, hr⟩ := Prod.mk.inj h <;> rw [hl, hr]
  · exact aux _
  · rw [add_comm]
    exact aux _

def manhattan (x : Point n) : ℝ := (freq x.1:ℝ) + (freq x.2:ℝ)

private def tilt (s : ℝ) (x : Point n) : ℝ :=
  cosh (s*freq x.1) * cosh (s*freq x.2)

private theorem tilt_step (s : ℝ) (x : Point n) :
    (tilt s (torusStep x .west) + tilt s (torusStep x .east) +
      tilt s (torusStep x .south) + tilt s (torusStep x .north)) / 4 ≤
      cosh s * tilt s x := by
  simp only [tilt, torusStep]
  have h := mul_le_mul_of_nonneg_right (fold_cosh s x.1) (cosh_pos (s*freq x.2)).le
  have k := mul_le_mul_of_nonneg_left (fold_cosh s x.2) (cosh_pos (s*freq x.1)).le
  linarith only [h,k]

private theorem tilt_sum (s : ℝ) (t : ℕ) (x : Point n) :
    ∑ z, single t x z * tilt s z ≤ cosh s ^ t * tilt s x := by
  induction t generalizing x with
  | zero => simp [single, ite_mul]
  | succ t ih =>
    rw [single_average, pow_succ, mul_assoc]
    have h := add_le_add (add_le_add (add_le_add (ih (torusStep x .west))
      (ih (torusStep x .east))) (ih (torusStep x .south))) (ih (torusStep x .north))
    refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_add, ← mul_add, ← mul_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tilt_step s x) (pow_nonneg (cosh_pos _).le _)

private theorem exp_weight (s : ℝ) (z : Point n) :
    exp (s*manhattan z) ≤ 4*tilt s z := by
  have h (a : ℝ) : exp a ≤ 2*cosh a := by rw [cosh_eq]; linarith [exp_pos (-a)]
  rw [manhattan, mul_add, exp_add]
  exact (mul_le_mul (h _) (h _) (exp_pos _).le
    (mul_nonneg (by norm_num) (cosh_pos _).le)).trans_eq (by unfold tilt; ring)


theorem translate_add_fin (x y : Point n) : translate x y = y+x := by
  have h (i j : Fin (2*n)) :
      (if i.val + j.val < 2*n then i.val+j.val else i.val+j.val-2*n) = (i+j).val := by
    rw [Fin.val_add]
    split
    next e => exact (Nat.mod_eq_of_lt e).symm
    next e => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  exact Prod.ext (Fin.ext (h y.1 x.1)) (Fin.ext (h y.2 x.2))

variable [NeZero (2*n)]

theorem single_sub (t : ℕ) (x y : Point n) :
    single t x y = single t 0 (y-x) := by
  have h := single_translate t x 0 (y-x)
  rwa [translate_add_fin, translate_add_fin, zero_add, sub_add_cancel] at h

theorem exponential_moment (s : ℝ) (t : ℕ) (x : Point n) :
    ∑ z, single t x z * exp (s*manhattan (z-x)) ≤ 4*exp (t*(s^2/2)) := by
  calc
    _ = ∑ z : Point n, single t 0 z * exp (s*manhattan z) :=
      Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => by rw [single_sub]; rfl
    _ ≤ ∑ z : Point n, 4*(single t 0 z * tilt s z) := by
      apply sum_le_sum
      intro z _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (exp_weight s z) (single_nonneg _ _ _)
    _ ≤ 4*exp (t*(s^2/2)) := by
      rw [← mul_sum, exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (tilt_sum s t (0 : Point n)).trans ?_
      rw [show tilt s (0 : Point n) = 1 by simp [tilt, freq], mul_one]
      exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _

#print axioms translate_add_fin
#print axioms single_sub
#print axioms exponential_moment

end Meeting.Four
