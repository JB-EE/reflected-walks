import Early

/-!
# The reference first-hit density from diagonal symmetries

Killing at all contacts leaves at most as much incoming mass as killing on
one signed diagonal. On that diagonal the symmetries force equal arrivals
at each site at every time. The mass lost through any finite horizon is at
most one. Only the all-contact arrivals need a summability hypothesis.
-/

namespace Meeting.Occupation
open Finset
variable {X A : Type} [Fintype X] {P : X → X → ℝ} {μ : X → ℝ}
  {hit : X → Prop} [DecidablePred hit] (o : Occupation P μ hit)

section Killing

variable (D : X → Prop) [DecidablePred D]

/-- Fewer killing sites allow more arrivals, including at time zero. -/
theorem smaller_target (sub : ∀ x, D x → hit x) (t : ℕ) (y : X) :
    o.a t y ≤ arrivals P μ D t y := by
  induction t generalizing y with
  | zero => rw [o.zero, arrivals]
  | succ t ih =>
    rw [o.step, arrivals]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (o.ppos x y)
    by_cases hd : D x
    · rw [if_pos hd, if_pos (sub x hd)]
    · rw [if_neg hd]
      split
      · exact (o.arrival_nonneg t x).trans (ih x)
      · exact ih x

/-- Invariance of the initial law, transition matrix and target propagates
to the entire sequence of first arrivals. -/
theorem arrival_symmetry (e : X ≃ X) (law : ∀ x, μ (e x) = μ x)
    (step : ∀ x y, P (e x) (e y) = P x y) (target : ∀ x, D (e x) ↔ D x)
    (t : ℕ) (y : X) : arrivals P μ D t (e y) = arrivals P μ D t y := by
  induction t generalizing y with
  | zero => rw [arrivals, law]
  | succ t ih =>
    simp only [arrivals]
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun x _ => ?_
    rw [step, ih, if_congr (target x) rfl rfl]

include o in
private theorem mass_loss (t : ℕ) :
    (∑ x, if D x then arrivals P μ D t x else 0) =
      (∑ x, arrivals P μ D t x) - ∑ y, arrivals P μ D (t + 1) y := by
  rw [eq_sub_iff_add_eq]
  simp only [arrivals]
  rw [sum_comm]
  simp only [← mul_sum, o.row, mul_one, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : D x <;> simp [hx]

end Killing

variable [Fintype A]

/-- Transitivity along one diagonal gives the sharp single-site bound,
even if some paths never reach that diagonal. -/
theorem diagonal_hit (f : A → X) (inj : Function.Injective f)
    (sub : ∀ x, x ∈ Set.range f → hit x)
    (symmetry : ∀ z z', ∃ e : X ≃ X, e (f z) = f z' ∧
      (∀ x, μ (e x) = μ x) ∧ (∀ x y, P (e x) (e y) = P x y) ∧
      (∀ x, e x ∈ Set.range f ↔ x ∈ Set.range f))
    (z : A) : o.w (f z) ≤ 1 / (Fintype.card A : ℝ) := by
  classical
  let D := fun x => x ∈ Set.range f
  let total := fun t => ∑ x, arrivals P μ D t x
  have loss (t : ℕ) : (Fintype.card A : ℝ) * o.a t (f z) ≤ total t - total (t + 1) := by
    calc
      _ = ∑ _ : A, o.a t (f z) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ w : A, arrivals P μ D t (f w) := by
        apply sum_le_sum
        intro w _
        obtain ⟨e, hw, hμ, hP, hD⟩ := symmetry z w
        rw [← hw, arrival_symmetry D e hμ hP hD]
        exact o.smaller_target D sub t (f z)
      _ = ∑ x, if D x then arrivals P μ D t x else 0 := by
        apply Fintype.sum_of_injective f inj
        · exact fun x hx => if_neg hx
        · exact fun w => (if_pos (show D (f w) from ⟨w, rfl⟩)).symm
      _ = _ := o.mass_loss D t
  rw [w, if_pos (sub (f z) ⟨z, rfl⟩)]
  apply le_of_tendsto' (o.finite (f z)).hasSum.tendsto_sum_nat
  intro n
  have hc : (0 : ℝ) < Fintype.card A :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have h₀ : total 0 = 1 := by simp only [total, arrivals, o.unit]
  have hn : 0 ≤ total n :=
    sum_nonneg fun x _ => (o.arrival_nonneg n x).trans (o.smaller_target D sub n x)
  rw [le_div_iff₀ hc, mul_comm, mul_sum]
  refine (sum_le_sum (fun t _ => loss t)).trans ?_
  rw [sum_range_sub', h₀]
  exact sub_le_self _ hn

variable [DecidableEq X] [DecidableEq A]

/-- Bound the reference marginal by counting all four signed diagonals.
Coincidences between different signs need no disjointness assumption. -/
theorem stationary_marginal (a : X → A) (d : Sign → A → X)
    (coord : ∀ i z, a (d i z) = z)
    (cover : ∀ x, hit x ↔ ∃ i, d i (a x) = x)
    (symmetry : ∀ i z z', ∃ e : X ≃ X, e (d i z) = d i z' ∧
      (∀ x, μ (e x) = μ x) ∧ (∀ x y, P (e x) (e y) = P x y) ∧
      (∀ x, e x ∈ Set.range (d i) ↔ x ∈ Set.range (d i)))
    (z : A) : marginal o.w a z ≤ 4 / (Fintype.card A : ℝ) := by
  refine (marginal_cover a d (fun x => (cover x).mp) o.w o.pos o.support z).trans ?_
  calc
    _ ≤ ∑ _i : Sign, 1 / (Fintype.card A : ℝ) := by
      refine sum_le_sum fun i _ => o.diagonal_hit (d i) ?_ ?_ (symmetry i) z
      · exact Function.LeftInverse.injective (f := d i) (g := a) (coord i)
      · rintro _ ⟨b, rfl⟩
        exact (cover _).mpr ⟨i, by rw [coord]⟩
    _ = _ := by simp [Sign, div_eq_mul_inv]

#print axioms smaller_target
#print axioms arrival_symmetry
#print axioms diagonal_hit
#print axioms stationary_marginal

end Meeting.Occupation
