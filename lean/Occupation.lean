import Hit

/-!
# First-hit probabilities and occupation before contact

An arrival at time t includes contact at that time but excludes all earlier
contacts. Only arrivals outside the hit set contribute to the next step.
Summability of arrivals is the finite-expectation hypothesis. Summing the
recursion gives the balance identity and hence total hit probability one.
-/

noncomputable section
namespace Meeting

variable {X : Type} [Fintype X]

/-- The initial law supplies time zero, including any initial hits. -/
def arrivals (P : X → X → ℝ) (start : X → ℝ) (hit : X → Prop) [DecidablePred hit] :
    ℕ → X → ℝ
  | 0 => start
  | t + 1 => fun y => ∑ x, (if hit x then 0 else arrivals P start hit t x) * P x y

/-- A stochastic chain with a summable sequence of arrivals at each state.
The hypotheses do not include the balance identity or normalization at the hit. -/
structure Occupation (P : X → X → ℝ) (start : X → ℝ) (hit : X → Prop)
    [DecidablePred hit] where
  ppos : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y = 1
  initial : ∀ x, 0 ≤ start x
  unit : ∑ x, start x = 1
  a : ℕ → X → ℝ
  zero : a 0 = start
  step : ∀ t y, a (t + 1) y = ∑ x, (if hit x then 0 else a t x) * P x y
  finite : ∀ x, Summable (fun t => a t x)

namespace Occupation

variable {P : X → X → ℝ} {start : X → ℝ} {hit : X → Prop} [DecidablePred hit]

/-- Use the recursively defined arrivals without supplying a sequence. -/
def ofSummable (ppos : ∀ x y, 0 ≤ P x y) (row : ∀ x, ∑ y, P x y = 1)
    (initial : ∀ x, 0 ≤ start x) (unit : ∑ x, start x = 1)
    (finite : ∀ x, Summable (fun t => arrivals P start hit t x)) :
    Occupation P start hit where
  ppos := ppos
  row := row
  initial := initial
  unit := unit
  a := arrivals P start hit
  zero := by rw [arrivals]
  step := fun _ _ => by rw [arrivals]
  finite := finite

variable (o : Occupation P start hit)

/-- The distribution at the first hit, including time zero. -/
def w (x : X) : ℝ := if hit x then ∑' t, o.a t x else 0

/-- The expected occupation strictly before the first hit. -/
def v (x : X) : ℝ := if hit x then 0 else ∑' t, o.a t x

theorem w_zero {x : X} (hx : ¬ hit x) : o.w x = 0 := if_neg hx

theorem v_zero {x : X} (hx : hit x) : o.v x = 0 := if_pos hx

theorem support (x : X) (hx : o.w x ≠ 0) : hit x := by
  by_contra hn
  exact hx (o.w_zero hn)

theorem live (x : X) (hx : o.v x ≠ 0) : ¬ hit x := fun h => hx (o.v_zero h)

theorem arrival_nonneg (t : ℕ) (x : X) : 0 ≤ o.a t x := by
  induction t generalizing x with
  | zero => rw [o.zero]; exact o.initial x
  | succ t ih =>
    rw [o.step]
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (o.ppos y x)
    split
    · exact le_rfl
    · exact ih y

theorem pos (x : X) : 0 ≤ o.w x := by
  unfold w
  split
  · exact tsum_nonneg fun t => o.arrival_nonneg t x
  · exact le_rfl

theorem vpos (x : X) : 0 ≤ o.v x := by
  unfold v
  split
  · exact le_rfl
  · exact tsum_nonneg fun t => o.arrival_nonneg t x

theorem hasSum_v (x : X) : HasSum (fun t => if hit x then 0 else o.a t x) (o.v x) := by
  by_cases hx : hit x
  · simp only [v, if_pos hx]
    exact hasSum_zero
  · simp only [v, if_neg hx]
    exact (o.finite x).hasSum

/-- Sum the recursion in time. Each outgoing row contributes its expected
occupation times its transition probabilities. -/
theorem flow : Balance P start o.w o.v := by
  intro y
  have tail : HasSum (fun t => o.a (t + 1) y) (∑ x, o.v x * P x y) := by
    simp only [o.step]
    exact hasSum_sum (f := fun x t => (if hit x then 0 else o.a t x) * P x y)
      (fun x _ => (o.hasSum_v x).mul_right (P x y))
  have allTimes := (hasSum_nat_add_iff (f := fun t => o.a t y) 1).mp tail
  rw [Finset.sum_range_one, o.zero, add_comm] at allTimes
  have splitMass : o.w y + o.v y = ∑' t, o.a t y := by
    by_cases hy : hit y <;> simp [w, v, hy]
  exact splitMass.trans allTimes.tsum_eq

/-- Apply balance to the constant observable to recover normalization. -/
theorem mass : ∑ x, o.w x = 1 := by
  have h := optional P start o.w o.v (fun _ => 1) o.flow
    (fun x _ => by simpa only [mul_one] using o.row x)
  simpa only [avg, mul_one, o.unit] using h

/-- The mean of an observable harmonic off the hit set is preserved at contact. -/
theorem harmonic (U : X → ℝ) (h : ∀ x, ¬ hit x → ∑ y, P x y * U y = U x) :
    avg o.w U = avg start U :=
  optional P start o.w o.v U o.flow (fun x hx => h x (o.live x hx))

#print axioms flow
#print axioms mass
#print axioms pos
#print axioms vpos
#print axioms harmonic

end Occupation
end Meeting
