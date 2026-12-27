import Density
import Source

/-!
# The corner-start density bound

Every hit over site z is covered by at least one of its four signed images.
Counting all four gives an upper bound even when several images coincide.
The unrestricted kernel controls early arrivals, and mixing controls later ones.
-/

namespace Meeting
open Finset ReflectedWalks.Parity

variable {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A]
  {hit : X → Prop}

/-- A nonnegative law supported on the hit set is bounded site by site by
the sum of its four image weights. The covering map need not be injective. -/
theorem marginal_cover (a : X → A) (d : Sign → A → X)
    (cover : ∀ x, hit x → ∃ i, d i (a x) = x) (w : X → ℝ)
    (pos : ∀ x, 0 ≤ w x) (support : ∀ x, w x ≠ 0 → hit x) (z : A) :
    marginal w a z ≤ ∑ i, w (d i z) := by
  calc
    _ ≤ ∑ x, ∑ i, if d i z = x then w x else 0 := by
      refine sum_le_sum fun x _ => ?_
      have hn (i : Sign) (_ : i ∈ univ) : 0 ≤ if d i z = x then w x else 0 := by
        split
        · exact pos x
        · exact le_rfl
      by_cases hx : a x = z
      · rw [if_pos hx]
        by_cases hz : w x = 0
        · exact hz.le.trans (sum_nonneg hn)
        obtain ⟨i, hi⟩ := cover x (support x hz)
        rw [hx] at hi
        exact (if_pos hi).symm.le.trans (single_le_sum hn (mem_univ i))
      · rw [if_neg hx]
        exact sum_nonneg hn
    _ = _ := by rw [sum_comm]; simp

namespace Occupation

variable {P : X → X → ℝ} {start μ χ : X → ℝ} [DecidablePred hit]
  (o : Occupation P start hit) (s : Occupation P μ hit)
  {T : ℕ} {K u M r : ℝ}

/-- The sum of early first-hit probabilities above a site costs at most
four times the one-image bound. -/
theorem early_marginal (a : X → A) (d : Sign → A → X)
    (cover : ∀ x, hit x → ∃ i, d i (a x) = x)
    (x₀ : X) (point : ∀ x, start x = if x = x₀ then 1 else 0)
    (tu : (T : ℝ) * u = 1)
    (bound : ∀ t < T, ∀ i z, |kernel P t x₀ (d i z)| ≤ K * u ^ 2) (z : A) :
    marginal (o.early T) a z ≤ 4 * K * u := by
  have he (x : X) : o.early T x ≤ ∑ t ∈ range T, o.a t x := by
    unfold early
    split
    · exact le_rfl
    · exact sum_nonneg fun t _ => o.arrival_nonneg t x
  have hn (x : X) : 0 ≤ o.early T x := by
    unfold early
    split
    · exact sum_nonneg fun t _ => o.arrival_nonneg t x
    · exact le_rfl
  have hs (x : X) (hx : o.early T x ≠ 0) : hit x := by
    by_contra h
    exact hx (if_neg h)
  refine (marginal_cover a d cover (o.early T) hn hs z).trans ?_
  calc
    _ ≤ ∑ _i : Sign, ∑ _t ∈ range T, K * u ^ 2 := by
      refine sum_le_sum fun i _ => (he (d i z)).trans ?_
      refine sum_le_sum fun t ht => (o.from_point x₀ point t (d i z)).trans ?_
      exact (abs_le.mp (bound t (mem_range.mp ht) i z)).2
    _ = 4 * K * u * ((T : ℝ) * u) := by
      simp only [sum_const, card_range, card_univ, Sign, Fintype.card_prod,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ = _ := by rw [tu, mul_one]

/-- Combine early visits and the period-two mixing estimate. -/
theorem corner_marginal (a : X → A) (d : Sign → A → X)
    (cover : ∀ x, hit x → ∃ i, d i (a x) = x)
    (x₀ : X) (point : ∀ x, start x = if x = x₀ then 1 else 0)
    (tu : (T : ℝ) * u = 1)
    (bound : ∀ t < T, ∀ i z, |kernel P t x₀ (d i z)| ≤ K * u ^ 2)
    (mix : Mixing P μ χ T M r) (stationary : ∀ z, marginal s.w a z ≤ 4 * u) (z : A) :
    marginal o.w a z ≤ (4 * K + 4 * (2 + M)) * u :=
  o.density_of_mixing s a mix (o.early_marginal a d cover x₀ point tu bound) stationary z

#print axioms marginal_cover
#print axioms early_marginal
#print axioms corner_marginal

end Occupation
end Meeting
