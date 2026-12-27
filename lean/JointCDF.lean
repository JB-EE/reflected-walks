import BoxTail

/-!
# Joint convergence in distribution

The joint CDF is the finite sum of actual first-hit probabilities.
All thresholds are real. The continuous limiting CDF is the product
of the mean-one exponential CDF and two uniform unit-interval CDFs.
-/
noncomputable section
namespace Meeting.Box
open Finset Meeting.Six Meeting.Place Meeting.Torus Meeting.Four Meeting.Three Filter Topology

def jointCDF (u a b : ℝ) (n : ℕ) : ℝ :=
  if hn : 0 < n then
    if 0 ≤ u then
      ∑ k ∈ range (clock u n + 1), firstTest hn (corner hn) (eval (rect a b)) k
    else 0
  else 0

def exponentialCDF (u : ℝ) := if 0 ≤ u then 1 - Real.exp (-u) else 0

theorem scaled_tick {n : ℕ} (hn : 1 < n) (k : ℕ) (u : ℝ) :
    (0 ≤ u ∧ k ∈ range (clock u n + 1)) ↔
      Real.pi * k / ((n:ℝ)^2 * Real.log n) ≤ u := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos h
  have hp : 0 < (n:ℝ)^2 * Real.log n := by positivity
  by_cases hu : 0 ≤ u
  · rw [and_iff_right hu, mem_range, Nat.lt_succ_iff, clock,
      Nat.le_floor_iff (by positivity), le_div_iff₀ Real.pi_pos, div_le_iff₀ hp,
      mul_comm (k:ℝ), mul_assoc u]
  · have e : 0 ≤ Real.pi * k / ((n:ℝ)^2 * Real.log n) := by positivity
    exact iff_of_false (fun w => hu w.1) (fun w => hu (e.trans w))

theorem joint_cdf_limit (u a b : ℝ) :
    Tendsto (jointCDF u a b) atTop (𝓝 (exponentialCDF u * cap a * cap b)) := by
  by_cases hu : 0 ≤ u
  · have h := (rectangle_limit (u := 0) le_rfl a b).sub (rectangle_limit hu a b)
    rw [neg_zero, Real.exp_zero, ← sub_mul, ← mul_assoc] at h
    rw [exponentialCDF, if_pos hu]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (tail_sub (rect a b) u hn).trans (by simp [jointCDF,hn,hu])
  · have e : jointCDF u a b = fun _ => 0 := by
      funext n
      simp [jointCDF, hu]
    rw [e, exponentialCDF, if_neg hu, zero_mul, zero_mul]
    exact tendsto_const_nhds

#print jointCDF
#check joint_cdf_limit
#print axioms scaled_tick
#print axioms joint_cdf_limit
end Meeting.Box
