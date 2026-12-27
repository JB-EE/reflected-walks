import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite Fourier sums. Orthogonality is for counting measure. -/
noncomputable section
namespace Meeting.Four
open Finset
open scoped ComplexConjugate Real
variable {L : ℕ} [NeZero L]

def char1 (j x : Fin L) : ℂ :=
  ZMod.stdAddChar (ZMod.finEquiv L j * ZMod.finEquiv L x)

theorem zval (j : Fin L) : ZMod.finEquiv L j = (j.val : ZMod L) := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast_of_lt j.isLt]
  cases L with
  | zero => exact Fin.elim0 j
  | succ m => rfl

theorem char1_add (j x y : Fin L) : char1 j (x+y) = char1 j x * char1 j y := by
  rw [char1, map_add, mul_add, AddChar.map_add_eq_mul]; rfl

theorem char1_exp (j x : Fin L) :
    char1 j x = Complex.exp (↑(2 * π * j.val * x.val / (L:ℝ)) * Complex.I) := by
  rw [char1, zval, zval, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  ring_nf

theorem sum_char1 (j : Fin L) :
    ∑ x, char1 j x = if j = 0 then (L:ℂ) else 0 := by
  by_cases h : j = 0
  · simp [char1, h, AddChar.map_zero_eq_one]
  rw [if_neg h]
  have ne : ZMod.finEquiv L j ≠ 0 := by
    rw [← map_zero (ZMod.finEquiv L)]
    exact (ZMod.finEquiv L).injective.ne h
  rw [show ∑ x, char1 j x = ∑ x : ZMod L, ZMod.stdAddChar (ZMod.finEquiv L j * x) from
    Fintype.sum_equiv (ZMod.finEquiv L).toEquiv _ _ (fun _ => rfl)]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L ne)

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I]
def Orth (e : I → X → ℂ) : Prop :=
  ∀ i j, ∑ x, e i x * conj (e j x) = if i = j then (Fintype.card X : ℂ) else 0

theorem char1_orth : Orth (char1 (L := L)) := by
  intro i j
  have e (x : Fin L) : char1 i x * conj (char1 j x) = char1 (i-j) x := by
    rw [char1, char1, char1, map_sub, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj]
  simp only [e, sum_char1, sub_eq_zero, Fintype.card_fin]

abbrev Grid (L : ℕ) := Fin L × Fin L

def wave (j x : Grid L) : ℂ := char1 j.1 x.1 * char1 j.2 x.2

theorem wave_orth : Orth (wave (L := L)) := by
  intro i j
  have e (x y : Fin L) : wave i (x,y) * conj (wave j (x,y)) =
      (char1 i.1 x * conj (char1 j.1 x)) * (char1 i.2 y * conj (char1 j.2 y)) := by
    simp only [wave, map_mul]; ring
  rw [Fintype.sum_prod_type]
  simp only [e, ← mul_sum, ← sum_mul, char1_orth _ _, Grid, Fintype.card_prod, Nat.cast_mul,
    Prod.ext_iff]
  split_ifs <;> simp_all

def series (e : I → X → ℂ) (c : I → ℂ) (x : X) : ℂ := ∑ i, c i * e i x

theorem parseval {e : I → X → ℂ} (he : Orth e) (c : I → ℂ) :
    (∑ x, ‖series e c x‖^2) = (Fintype.card X:ℝ) * ∑ i, ‖c i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have inner (i j : I) : ∑ x, c i * e i x * conj (c j * e j x) =
      if i = j then c i * conj (c i) * (Fintype.card X:ℂ) else 0 := by
    simp_rw [map_mul, show ∀ x, c i * e i x * (conj (c j) * conj (e j x)) =
      c i * conj (c j) * (e i x * conj (e j x)) from fun _ => by ring]
    rw [← mul_sum, he i j]
    split <;> simp_all
  simp only [series, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  simp only [inner, sum_ite_eq', mem_univ, if_true, mul_comm (Fintype.card X : ℂ)]

#print axioms sum_char1
#print axioms char1_orth
#print axioms wave_orth
#print axioms parseval
end Meeting.Four
