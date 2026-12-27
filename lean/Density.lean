import Occupation
import Parity

/-!
# Splitting the first-hit distribution at the mixing time

The first part of the proof compares two chains stopped on the same set.
The second part derives the comparison at time T from an estimate on the
unrestricted transition kernel, retaining its period-two term.
-/

noncomputable section
namespace Meeting.Occupation
open Finset ReflectedWalks.Parity

variable {X A : Type} [Fintype X] {P : X → X → ℝ} {start μ : X → ℝ}
  {hit : X → Prop} [DecidablePred hit] (o : Occupation P start hit)
  (s : Occupation P μ hit) {T : ℕ} {B C u : ℝ}

/-- Hits at times 0 through T-1. A hit at T belongs to the comparison term. -/
def early (T : ℕ) (y : X) : ℝ := if hit y then ∑ t ∈ range T, o.a t y else 0

/-- Killing on the same set preserves the pointwise comparison. -/
theorem arrival_shift (bound : ∀ y, o.a T y ≤ B * s.a 0 y) (t : ℕ) (y : X) :
    o.a (t + T) y ≤ B * s.a t y := by
  induction t generalizing y with
  | zero => rw [zero_add]; exact bound y
  | succ t ih =>
    rw [Nat.succ_add, o.step, s.step, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (o.ppos x y)
    by_cases hx : hit x
    · simp [hx]
    · simpa only [if_neg hx] using ih x

theorem hit_split (bound : ∀ y, o.a T y ≤ B * s.a 0 y) (y : X) :
    o.w y ≤ o.early T y + B * s.w y := by
  by_cases hy : hit y
  · simp only [w, early, if_pos hy]
    rw [← sum_add_tsum_nat_add T (o.finite y), ← tsum_mul_left]
    exact add_le_add le_rfl (tsum_le_tsum (fun t => o.arrival_shift s bound t y)
      ((summable_nat_add_iff T).mpr (o.finite y)) ((s.finite y).mul_left B))
  · simp [w, early, hy]

variable [DecidableEq A]

theorem marginal_split (a : X → A) (bound : ∀ y, o.a T y ≤ B * s.a 0 y) (z : A) :
    marginal o.w a z ≤ marginal (o.early T) a z + B * marginal s.w a z := by
  rw [marginal, marginal, marginal, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hy : a y = z
  · simpa only [if_pos hy] using o.hit_split s bound y
  · simp [hy]

/-- The stationary comparison costs a factor of four for the signed images. -/
theorem density (a : X → A) (hB : 0 ≤ B) (bound : ∀ y, o.a T y ≤ B * s.a 0 y)
    (he : ∀ z, marginal (o.early T) a z ≤ C * u)
    (hs : ∀ z, marginal s.w a z ≤ 4 * u) (z : A) :
    marginal o.w a z ≤ (C + 4 * B) * u := by
  refine (o.marginal_split s a bound z).trans ?_
  exact (add_le_add (he z) (mul_le_mul_of_nonneg_left (hs z) hB)).trans_eq (by ring)

section Unrestricted

private theorem iter_last (Y : X → ℝ) (t : ℕ) :
    iter P Y (t + 1) = iter P (act P Y) t := by
  induction t with
  | zero => simp only [iter]
  | succ t ih =>
    exact congrArg (act P) ih

/-- On nonnegative test functions, arrivals are bounded by unrestricted motion. -/
theorem arrival_avg (t : ℕ) (Y : X → ℝ) (hY : ∀ x, 0 ≤ Y x) :
    avg (o.a t) Y ≤ avg start (iter P Y t) := by
  induction t generalizing Y with
  | zero => rw [o.zero, iter]
  | succ t ih =>
    have hn : ∀ x, 0 ≤ act P Y x :=
      fun x => sum_nonneg fun y _ => mul_nonneg (o.ppos x y) (hY y)
    rw [iter_last]
    refine le_trans ?_ (ih (act P Y) hn)
    unfold avg
    simp only [o.step, sum_mul, mul_assoc]
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_right ?_ (hn x)
    split
    · exact o.arrival_nonneg t x
    · exact le_rfl

variable [DecidableEq X]

theorem arrival_kernel (t : ℕ) (y : X) :
    o.a t y ≤ avg start (fun x => kernel P t x y) := by
  have h := o.arrival_avg t (fun z => if z = y then 1 else 0)
    (fun z => by dsimp only; split <;> simp)
  simpa [avg, kernel] using h

theorem from_point (x₀ : X) (point : ∀ x, start x = if x = x₀ then 1 else 0)
    (t : ℕ) (y : X) : o.a t y ≤ kernel P t x₀ y := by
  simpa [avg, point] using o.arrival_kernel t y

theorem compare_kernel (x₀ : X) (point : ∀ x, start x = if x = x₀ then 1 else 0)
    (h : ∀ y, kernel P T x₀ y ≤ B * μ y) (y : X) : o.a T y ≤ B * s.a 0 y := by
  rw [s.zero]
  exact (o.from_point x₀ point T y).trans (h y)

/-- Unrestricted visits to contact states bound the early contribution. -/
theorem early_kernel (x₀ : X) (point : ∀ x, start x = if x = x₀ then 1 else 0)
    (T : ℕ) (y : X) :
    o.early T y ≤ if hit y then ∑ t ∈ range T, kernel P t x₀ y else 0 := by
  unfold early
  split
  · exact sum_le_sum fun t _ => o.from_point x₀ point t y
  · exact le_rfl

variable {χ : X → ℝ} {M r : ℝ}

/-- At time T the alternating part of the kernel contributes at most twice
the reference mass. The remainder costs at most M times that mass. -/
theorem compare_mixing (mix : Mixing P μ χ T M r) (y : X) :
    o.a T y ≤ (2 + M) * s.a 0 y := by
  rw [s.zero]
  refine (o.arrival_kernel T y).trans ?_
  refine (avg_mono o.initial (g := fun _ => (2 + M) * μ y) ?_).trans_eq
    (avg_const start o.unit _)
  intro x _
  have hk := (abs_le.mp (mix.entry 0 x y)).2
  rw [zero_add, pow_zero, mul_one] at hk
  have hp : (-1 : ℝ) ^ T * χ x * χ y ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul]
    exact mul_le_one₀ (mix.parity x) (abs_nonneg _) (mix.parity y)
  have hperiod : periodic μ χ T x y ≤ μ y * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mix.pos y)
  change kernel P T x y ≤ (2 + M) * μ y
  rw [add_mul]
  linarith only [hk, hperiod]

/-- A direct bound for any starting law using the same mixing estimate
as the period-two Poisson argument. -/
theorem density_of_mixing (a : X → A) (mix : Mixing P μ χ T M r)
    (he : ∀ z, marginal (o.early T) a z ≤ C * u)
    (hs : ∀ z, marginal s.w a z ≤ 4 * u) (z : A) :
    marginal o.w a z ≤ (C + 4 * (2 + M)) * u :=
  o.density s a (add_nonneg (by norm_num) mix.C_nonneg) (o.compare_mixing s mix) he hs z

end Unrestricted

#print axioms arrival_shift
#print axioms hit_split
#print axioms marginal_split
#print axioms density
#print axioms compare_kernel
#print axioms early_kernel
#print axioms compare_mixing
#print axioms density_of_mixing

end Meeting.Occupation
