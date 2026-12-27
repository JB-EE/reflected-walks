import Absorption
import Chain4
import TransitionCorner

/-! The actual arrival sequences for the two initial laws. -/
noncomputable section
namespace Meeting.Four
open ReflectedWalks.Images ReflectedWalks.UniformHits Meeting.Torus
variable {n : ℕ}

def occupation (hn : 0 < n) (p : State n → ℝ) (hi : ∀ x, 0 ≤ p x) (hu : ∑ x, p x = 1) :
    Occupation transition p touch := by
  letI : NeZero (2*n) := ⟨by omega⟩
  let d := graph (n := n) (false,false) 0
  have hd : touch d := (cover _).mpr ⟨(false,false),rfl⟩
  have hp : 0 < uniform d := by
    rw [uniform_mass hn]
    have hs := sites_pos hn
    unfold unitMass
    positivity
  exact Occupation.ofSummable transition_pos transition_row hi hu
    (absorption (pair_mixing hn) transition_pos transition_row (uniform_unit hn) d hd hp p hi)

def stationaryLaw (hn : 0 < n) : Occupation (transition (n := n)) uniform touch :=
  occupation hn _ (fun _ => by unfold uniform; positivity) (uniform_unit hn)

def cornersLaw (hn : 0 < n) :
    Occupation transition (fun y => if y = corner hn then 1 else 0) touch :=
  occupation hn _ (fun _ => by split <;> norm_num) (by simp)

def fromUniform (hn : 1 < n) : Scenario n := uniformScenario hn (stationaryLaw (by omega))

def fromCorners (hn : 1 < n) : Scenario n :=
  cornerScenario hn (stationaryLaw (by omega)) (cornersLaw (by omega))

theorem corner_density (hn : 1 < n) (a : Point n) :
    marginal (cornersLaw (show 0 < n by omega)).w firstSite a ≤
      (4*cornerConstant + 4*(2+576)) * unitMass n := (fromCorners hn).density a

theorem stationary_density (hn : 0 < n) (a : Point n) :
    marginal (stationaryLaw hn).w firstSite a ≤ 4 * unitMass n :=
  reference_density _ a

#print axioms occupation
#print axioms stationaryLaw
#print axioms cornersLaw
#print axioms corner_density
#print axioms stationary_density
end Meeting.Four
