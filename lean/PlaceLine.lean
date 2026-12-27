import PlaceGrid
import Mathlib.MeasureTheory.Integral.IntervalIntegral

/-!
# Quadrature on the folded circle

The two halves of the covering circle supply respectively the left and
right endpoints of every grid interval. The endpoint average differs
from the value anywhere in the interval by at most half its length.
-/

noncomputable section
namespace Meeting.Place
open Finset hiding fold
open ReflectedWalks.Images MeasureTheory
variable {n : ℕ} {g : ℝ → ℝ}

def LineLip (g : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |g x - g y| ≤ |x-y|

def line (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  1 / ((2*n:ℕ):ℝ) * ∑ i : Fin (2*n), g (coord i)

theorem line_eq (n : ℕ) (g : ℝ → ℝ) :
    line n g = ∑ i ∈ range n,
      (1 / (n:ℝ)) * ((g (i / (n:ℝ)) + g (((i+1:ℕ):ℝ) / n)) / 2) := by
  let s := fun i : ℕ => g ((fold n i:ℝ) / n)
  have split : ∑ i : Fin (2*n), g (coord i) =
      (∑ i ∈ range n, s i) + ∑ i ∈ range n, s (n+i) := by
    calc
      _ = ∑ i ∈ range (2*n), s i := Fin.sum_univ_eq_sum_range s _
      _ = _ := by rw [two_mul, sum_range_add]
  have left : ∑ i ∈ range n, s i = ∑ i ∈ range n, g (i / (n:ℝ)) := by
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    simp only [s, show fold n i = i by unfold fold; omega]
  have right : ∑ i ∈ range n, s (n+i) = ∑ i ∈ range n, g (((i+1:ℕ):ℝ) / n) := by
    rw [← sum_range_reflect (fun i => s (n+i))]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    simp only [s, show fold n (n+(n-1-i)) = i+1 by unfold fold; omega]
  rw [line, split, left, right, ← mul_sum, ← sum_div, sum_add_distrib, Nat.cast_mul,
    Nat.cast_ofNat, ← div_div]
  ring

theorem LineLip.integrable (hg : LineLip g) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a ≤ b) : IntervalIntegrable g volume a b := by
  have h : LipschitzOnWith 1 g (Set.Icc (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact hg x hx y hy
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact h.continuousOn.mono (Set.Icc_subset_Icc ha hb)

private theorem segment (hg : LineLip g) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a ≤ b) :
    |(b-a)*((g a + g b)/2) - ∫ x in a..b, g x| ≤ (b-a)/2 * (b-a) := by
  have err : ∀ x ∈ Set.uIoc a b, ‖(g a + g b)/2 - g x‖ ≤ (b-a)/2 := by
    rw [Set.uIoc_of_le hab]
    intro x hx
    obtain ⟨hax,hxb⟩ := Set.Ioc_subset_Icc_self hx
    have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨ha.trans hax, hxb.trans hb⟩
    have h₁ := hg a ⟨ha,hab.trans hb⟩ x hx'
    have h₂ := hg b ⟨ha.trans hab,hb⟩ x hx'
    rw [abs_of_nonpos (sub_nonpos.mpr hax)] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr hxb)] at h₂
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => (g a + g b)/2 - g x) err
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub intervalIntegrable_const
    (hg.integrable ha hb hab), intervalIntegral.integral_const, smul_eq_mul,
    abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

theorem line_error (hn : 0 < n) (hg : LineLip g) :
    |line n g - ∫ x in (0:ℝ)..1, g x| ≤ 1 / (n:ℝ) / 2 := by
  let a := fun i : ℕ => (i:ℝ)/n
  have hpos (i : ℕ) : 0 ≤ a i := by unfold a; positivity
  have hone (i : ℕ) (hi : i < n) : a (i+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hi)
  have hle (i : ℕ) : a i ≤ a (i+1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)
  have width (i : ℕ) : a (i+1) - a i = 1 / (n:ℝ) := by
    unfold a
    rw [← sub_div, Nat.cast_succ, add_sub_cancel_left]
  have total := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    (fun i hi => hg.integrable (hpos i) (hone i hi) (hle i))
  rw [show a 0 = 0 by simp [a], show a n = 1 by exact div_self (by positivity)] at total
  rw [line_eq, ← total, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, (1 / (n:ℝ) / 2) * (1 / (n:ℝ)) := by
      apply sum_le_sum
      intro i hi
      have e := segment hg (hpos i) (hone i (mem_range.mp hi)) (hle i)
      rw [width] at e
      exact e
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_left_comm, mul_one_div,
        div_self (by positivity), mul_one]

#print axioms line_eq
#print axioms LineLip.integrable
#print axioms line_error
end Meeting.Place
