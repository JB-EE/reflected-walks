import SectionThree

/-! The live transition matrix on the full state space, extended by zero. -/

noncomputable section
namespace Meeting.Six
open Meeting.Torus

def Q {n : ℕ} (x y : State n) : ℝ :=
  if touch x then 0 else if touch y then 0 else transition x y

#print axioms Q
end Meeting.Six
