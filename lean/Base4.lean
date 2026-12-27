import Modes

/-! The torus kernel and the meeting-location observable in Section 4.
Division by zero at the constant Fourier mode sets its coefficient to zero.
-/

noncomputable section
namespace Meeting.Four
open scoped Real

def coeff {L : ℕ} (i j : Fin L) : ℝ :=
  1 / ((L : ℝ)^2 * (Real.sin (π * (i.val : ℝ) / (L : ℝ))^2 +
    Real.sin (π * (j.val : ℝ) / (L : ℝ))^2))

def K {L : ℕ} [NeZero L] (x : Grid L) : ℝ :=
  (series wave (fun i : Grid L => (coeff i.1 i.2 : ℂ)) x).re

def ht {L : ℕ} [NeZero L] (x : Grid L) : ℝ :=
  K (x.1 + x.1, 0) + (K (0, x.2 + x.2) + K (x + x)) - 3 / (2 * (L : ℝ)^2)

end Meeting.Four
