import Mod4
import TransitionFourier

/-! The squared shortest distance has one-step drift at most one. The
bound survives wraparound and reversed steps at both folded boundaries.
This gives the fourth-moment hypothesis of the Section 5 window. -/
noncomputable section
namespace Meeting.Four
open ReflectedWalks.Images ReflectedWalks.Projection Meeting.Torus
open Finset hiding fold
variable {n : ℕ}

def dispSq (x : Point n) : ℝ := (freq x.1 : ℝ)^2 + (freq x.2 : ℝ)^2

def dispScale (x : Point n) : ℝ :=
  Real.sqrt (Real.sqrt (dispSq x / (sites n:ℝ)))

theorem dispScale_fourth (x : Point n) :
    dispScale x ^ 4 = dispSq x / (sites n:ℝ) := by
  unfold dispScale
  rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by unfold dispSq; positivity)]

theorem single_average (t : ℕ) (x : Point n) (f : Point n → ℝ) :
    ∑ z, single (t+1) x z * f z =
      ((∑ z, single t (torusStep x .west) z * f z) +
       (∑ z, single t (torusStep x .east) z * f z) +
       (∑ z, single t (torusStep x .south) z * f z) +
       (∑ z, single t (torusStep x .north) z * f z)) / 4 := by
  simp only [single, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]

private theorem axis_square (i : Fin (2*n)) :
    (freq (prev i) : ℝ)^2 + (freq (nextCoord i) : ℝ)^2 ≤ 2*(freq i:ℝ)^2 + 2 := by
  have h := fold_steps i
  have q (m : ℕ) : (dec m : ℝ)^2 + (inc n m : ℝ)^2 ≤ 2*(m:ℝ)^2+2 := by
    have he : (dec m : ℝ)^2 = ((m:ℝ)-1)^2 := by
      unfold dec
      split
      next hm => simp [hm]
      next => rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hi : (inc n m : ℝ) ≤ (m:ℝ)+1 := by
      exact_mod_cast (show inc n m ≤ m+1 by unfold inc; split <;> omega)
    rw [he]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (inc n m)) hi 2]
  dsimp only at h
  change (fold n (prev i).val : ℝ)^2 + (fold n (nextCoord i).val : ℝ)^2 ≤
    2*(fold n i.val:ℝ)^2 + 2
  split at h <;> obtain ⟨hl, hr⟩ := Prod.mk.inj h <;> rw [hl, hr]
  · exact q _
  · rw [add_comm]
    exact q _

theorem single_disp (t : ℕ) (x : Point n) :
    ∑ z, single t x z * dispSq z ≤ (t:ℝ) + dispSq x := by
  induction t generalizing x with
  | zero => simp [single, ite_mul]
  | succ t ih =>
    rw [single_average, Nat.cast_succ]
    have h := add_le_add (add_le_add (add_le_add (ih (torusStep x .west))
      (ih (torusStep x .east))) (ih (torusStep x .south))) (ih (torusStep x .north))
    apply (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 4)).trans
    simp only [dispSq, torusStep]
    linarith only [axis_square x.1, axis_square x.2]

theorem displacement_moment [NeZero (2*n)] (t : ℕ) :
    ∑ z : Point n, single t 0 z * (dispScale z)^4 ≤ (t:ℝ)/(sites n:ℝ) := by
  have h := single_disp t (0 : Point n)
  rw [show dispSq (0 : Point n) = 0 by simp [dispSq, freq], add_zero] at h
  simp only [dispScale_fourth, ← mul_div_assoc, ← sum_div]
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms dispScale_fourth
#print axioms single_average
#print axioms single_disp
#print axioms displacement_moment

theorem single_nonneg (t : ℕ) (x y : Point n) : 0 ≤ single t x y := by
  induction t generalizing x with
  | zero => rw [single]; split <;> norm_num
  | succ t ih =>
    rw [single]
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (ih _) (ih _)) (ih _)) (ih _))
      (by norm_num)

theorem single_mass (t : ℕ) (x : Point n) : ∑ z, single t x z = 1 := by
  induction t generalizing x with
  | zero => simp [single]
  | succ t ih =>
    simp only [single, ← sum_div, sum_add_distrib, ih]
    norm_num

theorem single_convolution (t u : ℕ) (x y : Point n) :
    single (t+u) x y = ∑ z, single t x z * single u z y := by
  induction t generalizing x with
  | zero => simp [single, ite_mul]
  | succ t ih =>
    rw [Nat.succ_add, single, single_average]
    simp only [ih]

theorem single_symm (t : ℕ) (x y : Point n) : single t x y = single t y x := by
  have sym (i a b : Fin (2*n)) : axis i a b = axis i b a := by
    rw [axis, axis, ← Real.cos_neg, ← mul_neg, neg_sub]
  rw [single_fourier, single_fourier]
  exact congrArg _ (sum_congr rfl fun k _ => by
    rw [Meeting.Torus.wave, Meeting.Torus.wave, sym k.1 x.1, sym k.2 x.2])

open ReflectedWalks.UniformHits

theorem single_translate (t : ℕ) (v x y : Point n) :
    single t (translate v x) (translate v y) = single t x y := by
  induction t generalizing x with
  | zero =>
    have h : translate v x = translate v y ↔ x = y := ⟨translate_cancel, congrArg _⟩
    simp [single, h]
  | succ t ih =>
    rw [single, single]
    simp only [translate_step, ih]

#print axioms single_nonneg
#print axioms single_mass
#print axioms single_convolution
#print axioms single_symm
#print axioms single_translate

end Meeting.Four
