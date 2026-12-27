import Identify
import ExactRadius
import FixedGrid
import JointCDF

/-! Entry point for the verification of the reflected-walk paper.
Only the explicit Gamma-function identification uses a published estimate. -/
noncomputable section
namespace Meeting.Result
open Meeting.Six Meeting.Three Meeting.Place Filter Topology Real ReflectedWalks.Parity

theorem paper :
    Main intercept ∧
    (∀ u : ℝ, 0 ≤ u → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ f : ℝ → ℝ → ℝ, Lip f → Bounded f →
        |testedTail u f n - Real.exp (-u) * integral f| ≤ C / Real.log n) ∧
    (∀ u a b : ℝ, Tendsto (Box.jointCDF u a b) atTop
      (𝓝 (Box.exponentialCDF u * Box.cap a * Box.cap b))) ∧
    (∀ n : ℕ, 0 < n → IsRadius (gridQ (n := n)) (root n) ∧ 0 < root n ∧ root n < 1) ∧
    (∀ n : ℕ, 0 < n → ∀ p : GridLive n, ∀ l : ℕ, ∃ a : ℝ, 0 < a ∧
      Tendsto (fun k : ℕ => iter gridQ (fun _ => 1) (2*k+l) p / root n^(2*k+l))
        atTop (𝓝 a)) :=
  ⟨intrinsic_main, fun _ hu => joint_profile hu, Box.joint_cdf_limit, fun _ hn =>
    ⟨(root_spec hn).1,(root_spec hn).2.2.1,(root_spec hn).2.2.2.1⟩, fun _ hn => fixed_grid hn⟩

#print Main
#print intercept
#print Meeting.Three.squareEstimate
#print Meeting.Three.cR
#check paper
#check named_main
#check main_on_subsequence
#check joint_limit
#check Box.joint_cdf_limit
#check Box.scaled_tick
#check fixed_grid
#check E0_one
#check E0_two
#check root_one
#check root_two
#print axioms paper
#print axioms named_main
#print axioms main_on_subsequence
end Meeting.Result
