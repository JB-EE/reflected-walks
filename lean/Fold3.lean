import Stop3

/-!
# First-contact tails on the original grid

The backward count uses the reversed exit rule. Its initial test excludes
time-zero meetings. The forward arrival recursion deletes contact states
before each new tick. Pairing the two recursions identifies both tails.
-/
noncomputable section
namespace Meeting.Three
open Finset hiding fold
open ReflectedWalks.Images ReflectedWalks.Projection ReflectedWalks.UniformHits
open ReflectedWalks.Parity Meeting.Torus Meeting.Four

variable {n : ℕ} {p : State n → ℝ}

private def row (t : ℕ) (x : State n) : ℝ :=
  (killed (bounce n) id (fun _ _ => 1) t (project x.val.1) (project x.val.2) : ℝ) /
    (16:ℝ)^t

private theorem row_zero (x : State n) : row 0 x = if touch x then 0 else 1 := by
  simp only [row, killed, id_eq, touch, meeting, decide_eq_true_eq, pow_zero, div_one]
  split <;> simp

private theorem row_succ (t : ℕ) (x : State n) :
    row (t+1) x = if touch x then 0 else act transition (row t) x := by
  rw [row, ← survival_rows, killed]
  simp only [touch, meeting, decide_eq_true_eq]
  split
  · simp
  · rw [act_step, pow_succ, div_mul_eq_div_div]
    simp only [row, ← survival_rows, tick, sum4, Nat.cast_add, dirs, pairs,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
      stepState, move, add_zero, add_div, add_assoc]

variable (o : Occupation transition p touch)

/-- At time k, pair arrivals that have avoided all earlier meetings with
the probability of avoiding contact at k and through the next t ticks. -/
private theorem remaining (k t : ℕ) :
    survival o (k+t) = ∑ x, o.a k x * row t x := by
  induction t generalizing k with
  | zero =>
    simp only [Nat.add_zero, survival, row_zero, mul_ite, mul_zero, mul_one]
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm k t 1, ih]
    simp only [o.step, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum]
    simp only [row_succ, act, ite_mul, mul_ite, zero_mul, mul_zero]

/-- Survival is the initial-law average of the folded grid path counts,
with each ordered pair of attempted direction histories weighted by 16⁻ᵗ. -/
theorem survival_folded (t : ℕ) :
    survival o t = ∑ x, p x *
      ((killed (bounce n) id (fun _ _ => 1) t (project x.val.1) (project x.val.2) : ℝ) /
        (16:ℝ)^t) := by
  simpa only [zero_add, o.zero, row] using remaining o 0 t

theorem mean_folded :
    HasSum (fun t : ℕ => ∑ x, p x *
      ((killed (bounce n) id (fun _ _ => 1) t (project x.val.1) (project x.val.2) : ℝ) /
        (16:ℝ)^t)) (mean o) :=
  (mean_tail o).congr_fun (fun t => (survival_folded o t).symm)

/-- From opposite corners this is a single survival row on the grid. -/
theorem survival_corners_folded (hn : 0 < n) (t : ℕ) :
    survival (cornersLaw hn) t =
      (killed (bounce n) id (fun _ _ => 1) t (0,0) (n,n) : ℝ) / (16:ℝ)^t := by
  have lo : project (corner hn).val.1 = (0,0) := by simp [corner, origin, project, fold]
  have hi : project (corner hn).val.2 = (n,n) := by
    simp only [corner, antipode, project, fold, Prod.mk.injEq]
    omega
  rw [survival_folded]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, lo, hi]

theorem mean_corners_folded (hn : 0 < n) :
    HasSum (fun t : ℕ =>
      (killed (bounce n) id (fun _ _ => 1) t (0,0) (n,n) : ℝ) / (16:ℝ)^t)
      (mean (cornersLaw hn)) :=
  (mean_tail (cornersLaw hn)).congr_fun (fun t => (survival_corners_folded hn t).symm)

#print axioms survival_folded
#print axioms mean_folded
#print axioms survival_corners_folded
#print axioms mean_corners_folded

end Meeting.Three
