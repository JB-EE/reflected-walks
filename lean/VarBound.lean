import VarLaw

/-!
# The stationary second moment of the centered mean hitting time

The point formula from Section 3 splits the fluctuation into the potential
and the conditional expectation of the trace. The density factor four and
the two explicit second moments from Section 4 suffice for every n > 0.
-/

noncomputable section
namespace Meeting.Six
open Finset ReflectedWalks.Images Meeting.Torus Meeting.Four Meeting.Three

private theorem centered_square {X : Type} [Fintype X] (p f : X → ℝ)
    (mass : ∑ x, p x = 1) (m : ℝ) (hm : ∑ x, p x * f x = m) (c : ℝ) :
    ∑ x, p x * (f x - c)^2 = (∑ x, p x * (f x - m)^2) + (m - c)^2 := by
  have alg (x : X) : p x * (f x - c)^2 =
      p x * (f x - m)^2 + (p x * f x - p x * m) * (2 * (m - c)) + p x * (m - c)^2 := by
    ring
  simp only [alg, sum_add_distrib, ← sum_mul, sum_sub_distrib, hm, mass, one_mul,
    sub_self, zero_mul, add_zero]

variable {n : ℕ} (hn : 0 < n)

/-- Jensen for the first-contact distribution, followed by mixing over starts. -/
theorem J_second (f : Point n → ℝ) :
    ∑ x, uniform x * (J hn f x)^2 ≤
      avg (stationaryLaw hn).w (fun y => (f (firstSite y))^2) := by
  rw [← J_uniform hn (fun a => (f a)^2)]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((stationaryLaw hn).initial x)
  have h := centered_square (pointLaw hn x).w (fun y => f (firstSite y))
    (pointLaw hn x).mass (J hn f x) rfl 0
  simp only [sub_zero] at h
  change _ ≤ ∑ y, (pointLaw hn x).w y * (f (firstSite y))^2
  rw [h]
  exact le_add_of_nonneg_left
    (sum_nonneg fun y _ => mul_nonneg ((pointLaw hn x).pos y) (sq_nonneg _))

section
variable [NeZero (2*n)]

theorem J_trace_second :
    ∑ x, uniform x * (J hn (trace (green n)) x)^2 ≤ 184384 := by
  refine (J_second hn (trace (green n))).trans ?_
  refine ((reference (stationaryLaw hn)).dominate (fun a => (trace (green n) a)^2)
    (fun _ => sq_nonneg _)).trans ?_
  change 4 * (unitMass n * ∑ a : Point n, (trace (green n) a)^2) ≤ 184384
  linarith only [trace_second (n := n)]

theorem e_trace (x : State n) :
    e hn x = (n:ℝ)^2 / 2 * (green n 0 0 + J hn (trace (green n)) x - Wpair x) := by
  have h : (sites n:ℝ) / 2 / 4 = (n:ℝ)^2 / 2 := by
    rw [sites]
    push_cast
    ring
  rw [← h]
  exact stop_point hn x

end

private theorem diff_sq (s c a b : ℝ) :
    (s^2 / 2 * (c + a - b) - s^2 / 2 * c)^2 ≤ s^4 / 2 * (a^2 + b^2) := by
  rw [← sub_nonneg, show s^4 / 2 * (a^2 + b^2) -
    (s^2 / 2 * (c + a - b) - s^2 / 2 * c)^2 = s^4 / 4 * (a + b)^2 by ring]
  positivity

/-- Section 6, equation (var), in squared probability norm with explicit constant. -/
theorem e_variance :
    ∑ x, uniform x * (e hn x - mean (stationaryLaw hn))^2 ≤ 110656 * (n:ℝ)^4 := by
  letI : NeZero (2*n) := ⟨by omega⟩
  let c := (n:ℝ)^2 / 2 * green n 0 0
  let u := J hn (trace (green n))
  have hu : ∑ x, uniform x * (u x)^2 ≤ 184384 := J_trace_second hn
  have hw : ∑ x : State n, uniform x * (Wpair x)^2 ≤ 36928 := W_second hn
  have h := centered_square uniform (e hn) (uniform_unit hn) _ (e_uniform hn) c
  calc
    _ ≤ ∑ x, uniform x * (e hn x - c)^2 := by
      rw [h]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ ∑ x, (n:ℝ)^4 / 2 * (uniform x * (u x)^2 + uniform x * (Wpair x)^2) := by
      refine sum_le_sum fun x _ => ?_
      rw [e_trace, ← mul_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (diff_sq _ _ _ _) ((stationaryLaw hn).initial x)
    _ ≤ (n:ℝ)^4 / 2 * (184384 + 36928) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hw) (by positivity)
    _ = _ := by ring

#print axioms J_second
#print axioms J_trace_second
#print axioms e_trace
#print axioms e_variance
end Meeting.Six
