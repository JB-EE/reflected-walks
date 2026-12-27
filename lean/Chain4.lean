import Mixing
import Mod4Moment

/-! The 16-attempt chain is symmetric and stochastic. Counting the
same-colour pairs using their duplicate-free enumeration normalizes
the invariant law used in the mixing estimate. -/
noncomputable section
namespace Meeting.Four
open Meeting.Torus ReflectedWalks.UniformHits Finset
variable {n : ℕ}

theorem transition_pos (x y : State n) : 0 ≤ transition x y := by
  unfold transition
  positivity

theorem state_card (n : ℕ) : Fintype.card (State n) = (starts n).length := by
  refine (Fintype.card_of_subtype (p := fun a => a ∈ starts n)
    (starts n).toFinset (fun _ => List.mem_toFinset)).trans ?_
  exact List.toFinset_card_of_nodup (starts_nodup n)

theorem uniform_unit (hn : 0 < n) : ∑ x : State n, uniform x = 1 := by
  have hp : 0 < (starts n).length := by
    have := starts_size n
    have : 0 < (2*n)^4 := by positivity
    omega
  unfold uniform
  rw [sum_const, card_univ, state_card, nsmul_eq_mul, mul_one_div, div_self (by positivity)]

#print axioms transition_pos
#print axioms state_card
#print axioms uniform_unit
end Meeting.Four
