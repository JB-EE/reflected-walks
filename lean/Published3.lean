import Origin3
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Consequence of the square trace estimate

The Ecevit–Yıldırım estimate enters as the explicit hypothesis `ey`.
The finite Fourier normalization, the correction for the alternating mode,
and the change of side length from 2n to n are proved here.
-/

noncomputable section
namespace Meeting.Three
open Real ReflectedWalks.Images

/-- Division by zero assigns the constant mode weight zero. -/
def squareTrace (n : ℕ) : ℝ := ∑ k : Point n, 1 / (1 - Torus.theta k)

def shift : ℝ :=
  eulerMascheroniConstant + log (4 * sqrt (2*π) / Gamma (1/4)^2)

def latticeMain (n : ℕ) : ℝ := 2/π * (log (side n) + shift)

def cR : ℝ :=
  1/3 + (eulerMascheroniConstant + log (8 * sqrt (2*π) / Gamma (1/4)^2)) / π

/-- The alternating mode costs exactly one half in the unnormalised trace. -/
theorem origin_sharp {n : ℕ} [NeZero (2*n)] (hn : 0 < n) {B : ℝ}
    (ey : |squareTrace n - side n ^ 2 * latticeMain n| ≤ B) :
    |Four.green n 0 0 - latticeMain n| ≤ (B + 1/2) / side n ^ 2 := by
  have hp := side_pos hn
  have e : Four.green n 0 0 - latticeMain n =
      (squareTrace n - side n ^ 2 * latticeMain n - 1/2) / side n ^ 2 := by
    rw [origin_exact hn, squareTrace]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (show 0 < side n ^ 2 by positivity)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (abs_sub _ _).trans (add_le_add ey (abs_of_pos (by norm_num)).le)

/-- Changing from the unfolded side 2n to n contributes log 2 to the shift. -/
theorem lattice_constant {n : ℕ} (hn : 0 < n) :
    (latticeMain n + 2/3)/2 = log n/π + cR := by
  have hp : 0 < 4 * sqrt (2*π) / Gamma (1/4)^2 := by positivity
  have he : 8 * sqrt (2*π) / Gamma (1/4)^2 =
      2 * (4 * sqrt (2*π) / Gamma (1/4)^2) := by ring
  rw [latticeMain, side, shift, cR, log_mul two_ne_zero (by positivity : (n:ℝ) ≠ 0),
    he, log_mul two_ne_zero hp.ne']
  ring

#print axioms origin_sharp
#print axioms lattice_constant
end Meeting.Three
