import Modes

/-! A doubled site receives at most two copies per coordinate.
The same finite-volume Parseval estimate works on lines and on the plane. -/
noncomputable section
namespace Meeting.Four
open Finset
variable {L : ℕ}

def twiceSite (x : Grid L) := x + x

theorem twice_cases (x : Fin L) :
    (x+x).val = 2*x.val ∨ (x+x).val + L = 2*x.val := by
  rw [Fin.val_add]
  by_cases h : x.val+x.val < L
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem doubled_sum (f : Fin L → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x, f (x+x) ≤ 2 * ∑ x, f x := by
  rw [← sum_fiberwise univ (fun x : Fin L => x+x) (fun x => f (x+x)), mul_sum]
  refine sum_le_sum fun i _ => ?_
  let a : Fin L := ⟨i.val / 2, by omega⟩
  let b : Fin L := ⟨(i.val + L) / 2, by omega⟩
  let s := univ.filter (fun x : Fin L => x+x=i)
  have h : s ⊆ {a,b} := by
    intro x hx
    have he := (mem_filter.mp hx).2
    have hd := twice_cases x
    rw [he] at hd
    simp only [mem_insert, mem_singleton, Fin.ext_iff, a, b]
    omega
  have hc : (s.card:ℝ) ≤ 2 := by exact_mod_cast (card_le_card h).trans card_le_two
  have ha := sum_le_card_nsmul s (fun x => f (x+x)) (f i) (fun x hx => by
    exact le_of_eq (congrArg f (mem_filter.mp hx).2))
  rw [nsmul_eq_mul] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right hc (hf i))

theorem doubled_plane (f : Grid L → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x, f (twiceSite x) ≤ 4 * ∑ x, f x := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h := doubled_sum (fun x : Fin L => ∑ y, f (x,y))
    (fun _ => sum_nonneg fun _ _ => hf _)
  refine (sum_le_sum (fun x _ => doubled_sum (fun y => f (x+x,y)) (fun _ => hf _))).trans ?_
  rw [← mul_sum]
  linarith only [h]

variable [NeZero L]

def xwave (i : Fin L) (x : Grid L) := char1 i x.1
def ywave (i : Fin L) (x : Grid L) := char1 i x.2

theorem xorth : Orth (xwave (L := L)) := by
  intro i j
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [xwave, char1_orth i j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Grid, Fintype.card_prod, Nat.cast_mul]
  split <;> simp

theorem yorth : Orth (ywave (L := L)) := by
  intro i j
  rw [Fintype.sum_prod_type]
  simp only [ywave, char1_orth i j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Grid, Fintype.card_prod, Nat.cast_mul]
  split <;> simp

variable {I : Type} [Fintype I] [DecidableEq I] {e : I → Grid L → ℂ}

omit [NeZero L] in
theorem energy (he : Orth e) (c : I → ℂ) :
    ∑ x, (series e c (twiceSite x)).re ^ 2 ≤ 4 * (L:ℝ)^2 * ∑ i, ‖c i‖^2 := by
  refine le_trans ?_ ((doubled_plane (fun x => ‖series e c x‖^2)
    (fun _ => sq_nonneg _)).trans_eq ?_)
  · refine sum_le_sum fun x _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (series e c (twiceSite x)).im]
  rw [parseval he]
  simp only [Grid, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring

def AdditiveMode (e : I → Grid L → ℂ) : Prop :=
  ∀ i x y, e i (x+y) = e i x * e i y

theorem energy_shift (he : Orth e) (add : AdditiveMode e) (c : I → ℂ) (z : Grid L) :
    ∑ x, ((series e c (twiceSite (x+z))).re - (series e c (twiceSite x)).re)^2 ≤
      4 * (L:ℝ)^2 * ∑ i, ‖c i‖^2 * ‖e i (twiceSite z) - 1‖^2 := by
  let d := fun i => c i * (e i (twiceSite z)-1)
  have eq (x : Grid L) :
      series e c (twiceSite (x+z)) - series e c (twiceSite x) = series e d (twiceSite x) := by
    rw [show twiceSite (x+z) = twiceSite x + twiceSite z by unfold twiceSite; abel]
    unfold series
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [add i]
    unfold d
    ring
  simp only [← Complex.sub_re, eq]
  simpa only [d, norm_mul, mul_pow] using energy he d

#print axioms doubled_sum
#print axioms doubled_plane
#print axioms energy
#print axioms energy_shift
end Meeting.Four
