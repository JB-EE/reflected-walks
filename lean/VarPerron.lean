import VarRayleigh
import VarTail
import Basics

/-!
# The killed walk has a Perron root strictly below one

Use the mean time as a Rayleigh test and then as the solution of the
Poisson equation against the unit-mass Perron vector. These two tests
bound the radius from below and identify its reciprocal gap exactly.
-/

noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Torus Meeting.Four Meeting.Three
open Rayleigh

variable {n : ℕ} (hn : 0 < n)

theorem Q_swap (f g : State n → ℝ) :
    ∑ x, f x * act Q g x = ∑ x, g x * act Q f x := by
  simp only [act, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [qs y x]
  ring

private theorem e_form :
    form Q (e hn) = normSq (e hn) - ∑ i, e hn i := by
  rw [form, normSq, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : touch i
  · rw [e_poisson hn i, if_pos hi]
    ring
  have h := e_act_Q hn i
  rw [if_neg hi] at h
  rw [show act Q (e hn) i = e hn i - 1 by linarith only [h]]
  ring

theorem e_lower {r : ℝ} (hp : 0 < mean (stationaryLaw hn))
    (hm : ∀ g : State n → ℝ, form Q g ≤ r * normSq g) :
    1 - 1 / mean (stationaryLaw hn) ≤ r := by
  let c := uniform (corner hn)
  let m := mean (stationaryLaw hn)
  have hc : 0 ≤ c := (stationaryLaw hn).initial _
  have hmass : c * ∑ i, e hn i = m := by
    rw [mul_sum]
    exact e_uniform hn
  have hsq : m^2 ≤ c * normSq (e hn) := by
    have h : 0 ≤ ∑ i, c * (e hn i - m)^2 :=
      sum_nonneg fun _ _ => mul_nonneg hc (sq_nonneg _)
    have halg (i : State n) : c * (e hn i - m)^2 =
        c * (e hn i)^2 - 2 * m * (c * e hn i) + c * m^2 := by ring
    have hunit : ∑ _i : State n, c = 1 := uniform_unit hn
    simp only [halg, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      hmass, hunit, one_mul] at h
    unfold normSq
    linarith only [h]
  have h := mul_le_mul_of_nonneg_left (hm (e hn)) hc
  rw [e_form, mul_sub, hmass] at h
  apply sub_le_comm.mpr
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc, ← sq, one_mul]
  by_cases hr : 1 - r ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg _)).trans hp.le
  exact (mul_le_mul_of_nonneg_left hsq (le_of_not_ge hr)).trans (by
    change _ ≤ m
    linarith only [h])

/-- The reciprocal gap is the exact mean under the Perron law. -/
theorem perron_mean {r : ℝ} {w : State n → ℝ} (hr : 0 < r)
    (hw : ∑ x, w x = 1) (he : ∀ x, act Q w x = r * w x) :
    (1 - r) * ∑ x, w x * e hn x = 1 := by
  have ht (x : State n) (hx : touch x) : w x = 0 := by
    have h := he x
    simp only [act, Q, if_pos hx, zero_mul, sum_const_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hr.ne'
  have h₁ (x : State n) : w x * act Q (e hn) x = w x * e hn x - w x := by
    by_cases hx : touch x
    · simp [ht x hx]
    have h := e_act_Q hn x
    rw [if_neg hx] at h
    rw [show act Q (e hn) x = e hn x - 1 by linarith only [h]]
    ring
  have h₂ (x : State n) : e hn x * act Q w x = r * (w x * e hn x) := by
    rw [he]
    ring
  have h := Q_swap w (e hn)
  simp only [h₁, h₂, sum_sub_distrib, hw, ← mul_sum] at h
  linarith only [h]

theorem perron (hp : 0 < mean (stationaryLaw hn)) :
    ∃ r : ℝ, IsRadius (Q (n := n)) r ∧ 1 - 1 / mean (stationaryLaw hn) ≤ r ∧
      r < 1 ∧ ∃ w : State n → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧
        (∀ x, act Q w x = r * w x) := by
  obtain ⟨r,hr,hm,w,hw,hw1,he⟩ := perron_pair Q q0 qs (corner hn)
  refine ⟨r, hr, e_lower hn hp hm, ?_, w, hw, hw1, he⟩
  by_contra! h
  have h0 : 0 ≤ ∑ x, w x * e hn x :=
    sum_nonneg fun x _ => mul_nonneg (hw x)
      (sum_nonneg (s := univ) fun y _ => (pointLaw hn x).vpos y)
  have hs := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) h0
  rw [perron_mean hn (lt_of_lt_of_le zero_lt_one h) hw1 he] at hs
  exact (not_le_of_gt zero_lt_one) hs

#print axioms Q_swap
#print axioms e_lower
#print axioms perron_mean
#print axioms perron
end Meeting.Six
