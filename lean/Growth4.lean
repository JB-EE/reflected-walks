import Base4
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lower bound on the diagonal Green function

The triangular block `0 ≤ j < i < n` contributes a harmonic sum. Its rows
are disjoint from the half-period row, so the latter can pay for the
subtraction of the coefficient at `(n,n)`.
-/

noncomputable section
namespace Meeting.Four
open Finset
open scoped Real

variable {L n : ℕ}

private def entry (L i j : ℕ) : ℝ :=
  1 / ((L : ℝ)^2 * (Real.sin (π * i / (L : ℝ))^2 + Real.sin (π * j / (L : ℝ))^2))

private def entryRow (L i : ℕ) : ℝ := ∑ j ∈ range L, entry L i j

private lemma entry_nonneg (L i j : ℕ) : 0 ≤ entry L i j := by
  unfold entry
  positivity

private lemma K_origin_sum [NeZero L] :
    K (0 : Grid L) = ∑ i ∈ range L, entryRow L i := by
  have z (i : Fin L) : char1 i 0 = 1 := by simp [char1, AddChar.map_zero_eq_one]
  simp only [K, series, Fintype.sum_prod_type, Complex.re_sum, wave, Prod.fst_zero,
    Prod.snd_zero, z, mul_one, Complex.ofReal_re]
  rw [← Fin.sum_univ_eq_sum_range (entryRow L)]
  apply sum_congr rfl
  intro i _
  exact Fin.sum_univ_eq_sum_range (entry L i.val) L

private lemma entry_lower {i j : ℕ} (hi : i < L) (hj : j < i) :
    1 / (2 * π^2 * (i : ℝ)^2) ≤ entry L i j := by
  have hi0 : 0 < i := by omega
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (hi0.trans hi)
  have hs := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < π * i / (L : ℝ))
    ((div_lt_iff₀ hL).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hi) Real.pi_pos))
  have he : π * j / (L : ℝ) ≤ π * i / (L : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hj.le) Real.pi_pos.le) hL.le
  unfold entry
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ (L : ℝ)^2 * ((π * i / (L : ℝ))^2 + (π * i / (L : ℝ))^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact add_le_add Real.sin_sq_le_sq
        (Real.sin_sq_le_sq.trans (pow_le_pow_left₀ (by positivity) he 2))
    _ = _ := by field_simp; ring

private lemma row_lower {i : ℕ} (hi : i < L) :
    1 / (2 * π^2) * (1 / (i : ℝ)) ≤ entryRow L i := by
  have sub : range i ⊆ range L := range_mono hi.le
  have aux : 1 / (2 * π^2) * (1 / (i : ℝ)) =
      ∑ _j ∈ range i, 1 / (2 * π^2 * (i : ℝ)^2) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    by_cases hi0 : i = 0
    · simp [hi0]
    have h : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi0
    field_simp
    ring
  rw [aux]
  exact (sum_le_sum fun j hj => entry_lower hi (mem_range.mp hj)).trans
    (sum_le_sum_of_subset_of_nonneg sub fun j _ _ => entry_nonneg L i j)

private lemma harmonic_lower (hn : 0 < n) :
    Real.log n ≤ ∑ i ∈ range n, 1 / (i : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · simp [hz]
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n : ℝ)+1) / n)
    rw [Real.log_div (by positivity) hp.ne', add_div, div_self hp.ne'] at h
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith only [ih (Nat.pos_of_ne_zero hz), h]

private lemma mid_lower (hn : 0 < n) :
    1 / (2 * ((2*n : ℕ) : ℝ)^2) ≤ entryRow (2*n) n := by
  have h : π * n / ((2*n : ℕ) : ℝ) = π/2 := by
    push_cast
    field_simp
    ring
  have he : 1 / (2 * ((2*n : ℕ) : ℝ)^2) = entry (2*n) n n := by
    rw [entry, h, Real.sin_pi_div_two, one_pow, one_add_one_eq_two, mul_comm]
  rw [he]
  exact single_le_sum (f := entry (2*n) n) (fun j _ => entry_nonneg _ _ j)
    (mem_range.mpr (by omega))

/-- A logarithmic lower bound after removing the half-period coefficient. -/
theorem green_growth {n : ℕ} [NeZero (2*n)] (hn : 1 < n) :
    (1 / (2 * Real.pi^2)) * Real.log n ≤
      K (0 : Grid (2*n)) - 1 / (2 * ((2*n : ℕ) : ℝ)^2) := by
  rw [le_sub_iff_add_le, K_origin_sum]
  calc
    _ ≤ (∑ i ∈ range n, entryRow (2*n) i) + entryRow (2*n) n := by
      apply add_le_add _ (mid_lower (by omega))
      refine (mul_le_mul_of_nonneg_left (harmonic_lower (by omega : 0 < n))
        (by positivity : 0 ≤ 1 / (2 * π^2))).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun i hi => row_lower ((mem_range.mp hi).trans (by omega))
    _ ≤ _ := by
      rw [← sum_range_succ]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
        sum_nonneg fun j _ => entry_nonneg (2*n) i j

#print axioms green_growth
end Meeting.Four
