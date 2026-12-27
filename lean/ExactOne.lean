import ExactMean
import ExactRows

/-!
# The two-by-two grid

Exactly eight of the sixteen ordered attempts survive from every live
start. All rows of every power, the corner mean and the radius follow.
-/
noncomputable section
namespace Meeting.Six
open Finset Meeting.Torus Meeting.Four Meeting.Three
open ReflectedWalks.Projection ReflectedWalks.Parity Folding

private theorem binary_site (p : Site) (hp : inGrid 1 p) :
    p = (0,0) ∨ p = (0,1) ∨ p = (1,0) ∨ p = (1,1) := by
  obtain ⟨x,y⟩ := p
  simp only [inGrid, Prod.mk.injEq] at hp ⊢
  omega

private theorem eight_attempts (p q : Site) (hp : inGrid 1 p) (hq : inGrid 1 q) :
    p ≠ q → color p = color q → killed (bounce 1) id (fun _ _ => 1) 1 p q = 8 := by
  rcases binary_site p hp with rfl | rfl | rfl | rfl <;>
    rcases binary_site q hq with rfl | rfl | rfl | rfl <;> decide +kernel

theorem grid_one_row (p : GridLive 1) : act gridQ (fun _ => 1) p = 1/2 := by
  change iter gridQ (fun _ => 1) 1 p = _
  obtain ⟨hp,hq,hd,hc⟩ := p.property
  rw [grid_rows (by decide : 0 < 1), eight_attempts _ _ hp hq hd hc]
  norm_num

theorem grid_one_power (t : ℕ) (p : GridLive 1) :
    iter gridQ (fun _ => 1) t p = (1/2)^t := by
  induction t generalizing p with
  | zero => rw [iter, pow_zero]
  | succ t ih =>
    have h := grid_one_row p
    simp only [act,mul_one] at h
    rw [iter, act]
    simp only [ih, ← sum_mul,h,pow_succ']

theorem live_one_power (t : ℕ) (x : State 1) :
    iter Q live t x = (1/2)^t * live x := by
  rw [pull_rows,live]
  split
  · next hx => rw [pull_hit _ x hx,mul_zero]
  · next hx => rw [pull_eq _ x (index x hx) rfl,grid_one_power,mul_one]

theorem S_one_exact (t : ℕ) : S 1 t = (1/2)^t := by
  have hn : 0 < 1 := by decide
  rw [s_actual hn,survival_corners]
  change iter Q live t (corner hn) = _
  rw [live_one_power,live,if_neg (by decide +kernel : ¬ touch (corner Nat.zero_lt_one)), mul_one]

theorem E0_one : E0 1 = 2 := by
  have hn : 0 < 1 := by decide
  have h := (S_shift hn 1).unique (((S_sum hn).mul_left (1/2)).congr_fun
    (fun t => by rw [S_one_exact, S_one_exact, pow_succ']))
  rw [sum_range_one,S_one_exact,pow_zero] at h
  linarith only [h]

theorem root_one : root 1 = 1/2 := by
  obtain ⟨w,_,hw⟩ := perron_rows (by decide : 0 < 1)
  have h : avg w (iter Q live 1) = 1/2 * avg w (iter Q live 0) := by
    simp only [avg,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [live_one_power,live_one_power,pow_one,pow_zero,one_mul,mul_left_comm]
  simpa only [hw,pow_one,pow_zero,mul_one] using h

#print axioms grid_one_row
#print axioms grid_one_power
#print axioms live_one_power
#print axioms S_one_exact
#print axioms E0_one
#print axioms root_one
end Meeting.Six
