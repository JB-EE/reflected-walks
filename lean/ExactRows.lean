import Spectral
import Bridge

/-!
# Survival rows and the spectral radius

Folding identifies all row sums of powers of the original killed matrix
with normalized path counts. Averaging the lifted rows against a Perron
probability vector gives powers of the radius.
-/
noncomputable section
namespace Meeting.Six
open Finset Meeting.Torus Meeting.Four Meeting.Three
open ReflectedWalks.Images ReflectedWalks.Projection ReflectedWalks.Parity Folding
variable {n : ℕ}

theorem iter_live_folded (hn : 0 < n) (x : State n) (t : ℕ) :
    iter Q live t x =
      (killed (bounce n) id (fun _ _ => 1) t (project x.val.1) (project x.val.2) : ℝ) /
        16^t := by
  change iter Q (fun y => if touch y then 0 else 1) t x = _
  rw [← survival_iter hn, survival_folded]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

theorem pull_rows (t : ℕ) :
    iter (Q (n := n)) live t = pull (iter gridQ (fun _ => 1) t) := by
  induction t with
  | zero =>
    funext x
    rw [iter, iter, live]
    split
    · exact (pull_hit _ _ (by assumption)).symm
    · next hx => exact (pull_eq (fun _ => 1) x (index x hx) rfl).symm
  | succ t ih =>
    rw [iter, ih, iter]
    exact funext (intertwine _)

theorem grid_rows (hn : 0 < n) (p : GridLive n) (t : ℕ) :
    iter gridQ (fun _ => 1) t p =
      (killed (bounce n) id (fun _ _ => 1) t p.val.1 p.val.2 : ℝ) / 16^t := by
  obtain ⟨x,hx⟩ := onto hn p
  rw [← pull_eq (iter gridQ (fun _ => 1) t) x p hx, ← pull_rows, iter_live_folded hn, ← hx]
  rfl

theorem perron_rows (hn : 0 < n) :
    ∃ w : State n → ℝ, (∀ x, 0 ≤ w x) ∧
      ∀ t : ℕ, avg w (iter Q live t) = (root n)^t := by
  obtain ⟨r,hr,_,_,w,hp,hw,he⟩ := perron hn (stationary_mean_pos hn)
  have h := root_spec hn
  have hu := hr.unique h.2.1 q0
  subst r
  have hm (x : State n) : w x * live x = w x := by
    rw [live]
    split
    · next hx =>
      have hwx := he x
      simp only [act, Q, if_pos hx, zero_mul, sum_const_zero] at hwx
      rw [(mul_eq_zero.mp hwx.symm).resolve_left h.2.2.1.ne', zero_mul]
    · rw [mul_one]
  refine ⟨w,hp,fun t => ?_⟩
  rw [eval_mode he]
  simp only [avg,hm,hw,mul_one]

#print axioms iter_live_folded
#print axioms pull_rows
#print axioms grid_rows
#print axioms perron_rows
end Meeting.Six
