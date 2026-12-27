import SectionThree

/-! The regular remainder of the Fourier weight and its rectangular refinement. -/

noncomputable section
namespace Meeting.Three
open Real

def errCell (n : ℕ) (p : ℤ × ℤ) := weight n p - w p/π^2

def subCell (m : ℕ) (p : ℤ × ℤ) (u : ℕ × ℕ) : ℤ × ℤ :=
  ((m:ℤ)*p.1 + (u.1:ℤ), (m:ℤ)*p.2 + (u.2:ℤ))

#print axioms errCell
#print axioms subCell
end Meeting.Three
