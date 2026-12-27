import Mod4Tilt
import MixingSup

/-!
# A Gaussian upper bound through four diffusion times

Split the time interval into two nearly equal parts. For every intermediate
site one of the two displacements has at least half the required length.
The spectral supremum estimate controls one interval, and the exponential
moment estimate controls the other. The argument includes time zero.
-/

noncomputable section
namespace Meeting.Four
open Real ReflectedWalks.Images Meeting.Torus
open Finset hiding fold
variable {n : ℕ}

private theorem axis_triangle (x y z : Fin (2*n)) :
    (freq (y-x):ℝ) ≤ (freq (z-x):ℝ) + (freq (z-y):ℝ) := by
  exact_mod_cast (show freq (y-x) ≤ freq (z-x) + freq (z-y) by
    rw [freq_sub, freq_sub, freq_sub]
    unfold ReflectedWalks.Images.dist fold
    omega)

theorem manhattan_triangle (x y z : Point n) :
    manhattan (y-x) ≤ manhattan (z-x) + manhattan (z-y) := by
  simp only [manhattan, Prod.fst_sub, Prod.snd_sub]
  linarith only [axis_triangle x.1 y.1 z.1, axis_triangle x.2 y.2 z.2]

private theorem middle_weight (x y z : Point n) {s : ℝ} (hs : 0 ≤ s) :
    exp (s*manhattan (y-x)/2) ≤
      exp (s*manhattan (z-x)) + exp (s*manhattan (z-y)) := by
  have h := mul_le_mul_of_nonneg_left (manhattan_triangle x y z) hs
  rcases le_total (s*manhattan (z-x)) (s*manhattan (z-y)) with e|e
  · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith))
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith)) (exp_pos _).le

private theorem multiply_weight {p q A B E H : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ep : p ≤ H) (eq : q ≤ H) (he : E ≤ A+B) :
    p*q*E ≤ H*(p*A+q*B) := by
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hp hq)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right eq (mul_nonneg hp ha),
    mul_le_mul_of_nonneg_right ep (mul_nonneg hq hb)]

private theorem weighted_point (hn : 0 < n) (t : ℕ) (ht : t ≤ 4*sites n)
    (x y : Point n) {s : ℝ} (hs : 0 ≤ s) :
    single t x y * exp (s*manhattan (y-x)/2) ≤
      2048/((t:ℝ)+1) * exp (((t:ℝ)+1)*(s^2/2)) := by
  letI : NeZero (2*n) := ⟨by omega⟩
  let a := t/2
  let b := t-a
  have ha : a ≤ t := by unfold a; omega
  have hb : b ≤ t := by unfold b; omega
  have h : a+b = t := by unfold b; omega
  let H := 256/((t:ℝ)+1)
  have sup (u : ℕ) (hu : u ≤ t) (hv : t+1 ≤ 2*(u+1)) (w z : Point n) :
      single u w z ≤ H := by
    refine (le_abs_self _).trans ((single_sup hn u (hu.trans ht) w z).trans ?_)
    unfold H
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h' : (t:ℝ)+1 ≤ 2*((u:ℝ)+1) := by exact_mod_cast hv
    linarith
  have mass (u : ℕ) (hu : u ≤ t) (w : Point n) :
      ∑ z, single u w z * exp (s*manhattan (z-w)) ≤
        4*exp (((t:ℝ)+1)*(s^2/2)) := by
    refine (exponential_moment s u w).trans ?_
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hu).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
  calc
    _ = ∑ z, single a x z * single b y z * exp (s*manhattan (y-x)/2) := by
      rw [← sum_mul, ← h, single_convolution]
      exact congrArg (· * _) (sum_congr rfl fun z _ => by rw [single_symm b z y])
    _ ≤ ∑ z, H * (single a x z * exp (s*manhattan (z-x)) +
        single b y z * exp (s*manhattan (z-y))) := by
      apply sum_le_sum
      intro z _
      exact multiply_weight (single_nonneg _ _ _) (single_nonneg _ _ _)
        (exp_pos _).le (exp_pos _).le (sup a ha (by unfold a; omega) x z)
        (sup b hb (by unfold b a; omega) y z) (middle_weight x y z hs)
    _ ≤ H * (4*exp (((t:ℝ)+1)*(s^2/2)) + 4*exp (((t:ℝ)+1)*(s^2/2))) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (mass a ha x) (mass b hb y))
        (by unfold H; positivity)
    _ = _ := by unfold H; ring

private theorem best_scale {D T : ℝ} (hT : 0 < T) :
    T*((D/(2*T))^2/2) - (D/(2*T))*D/2 = -(D^2/(8*T)) := by
  field_simp
  ring

/-- Section 4's heat-kernel bound with explicit constants. -/
theorem gaussian (hn : 0 < n) (t : ℕ) (ht : t ≤ 4*sites n) (x y : Point n) :
    |single t x y| ≤ 2048 / ((t:ℝ)+1) * exp (-(dispSq (y-x) / (8*((t:ℝ)+1)))) := by
  let D := manhattan (y-x)
  let T := (t:ℝ)+1
  have hT : 0 < T := by unfold T; positivity
  have hD : 0 ≤ D := by unfold D manhattan; positivity
  have hd : dispSq (y-x) ≤ D^2 := by
    unfold D manhattan dispSq
    nlinarith [show 0 ≤ (freq (y-x).1:ℝ)*freq (y-x).2 by positivity]
  rw [abs_of_nonneg (single_nonneg _ _ _)]
  calc
    _ ≤ (2048/T * exp (T*((D/(2*T))^2/2))) / exp ((D/(2*T))*D/2) :=
      (le_div_iff₀ (exp_pos _)).mpr (weighted_point hn t ht x y (by positivity))
    _ = 2048/T * exp (-(D^2/(8*T))) := by
      rw [mul_div_assoc, ← exp_sub, best_scale hT]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_right hd (by positivity)))) (by positivity)

#print axioms manhattan_triangle
#print axioms gaussian

end Meeting.Four
