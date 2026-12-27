import ExactMean
import ExactRows

/-!
# Exact Perron root on the three-by-three grid

Averaging the vector recurrence gives a polynomial for the radius.
A one-step lower bound, checked with multiplicities for each live pair,
selects the larger positive root.
-/
noncomputable section
namespace Meeting.Six
open Finset Reflected ReflectedWalks ReflectedWalks.Projection
open ReflectedWalks.Parity Meeting.Torus Meeting.Four Folding

private theorem even_color (p : SmallGrid.Site) :
    SmallGrid.evenSite p = decide (color (Bridge.site p) = 0) := by
  obtain ⟨x,y⟩ := p
  cases x <;> cases y <;> rfl

private theorem ten_attempts (p q : SmallGrid.Site) :
    p ≠ q → 10 ≤ SmallGrid.survival 1 p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  cases x <;> cases y <;> cases u <;> cases v <;> decide +kernel

private theorem grid_pair_two (p : GridLive 2) :
    ∃ a b : SmallGrid.Site, a ≠ b ∧ SmallGrid.evenSite a = SmallGrid.evenSite b ∧
      ∀ t : ℕ, iter gridQ (fun _ => 1) t p = (SmallGrid.survival t a b : ℝ) / 16^t := by
  obtain ⟨a,ha⟩ := (Bridge.site_range _).mpr p.property.1
  obtain ⟨b,hb⟩ := (Bridge.site_range _).mpr p.property.2.1
  refine ⟨a,b,?_,?_,fun t => ?_⟩
  · exact fun h => p.property.2.2.1 (ha.symm.trans ((congrArg Bridge.site h).trans hb))
  · rw [even_color, even_color, ha, hb, p.property.2.2.2]
  · rw [grid_rows (by decide : 0 < 2), Bridge.survival_eq, ha, hb]

theorem grid_two_recurrence (p : GridLive 2) (t : ℕ) :
    iter gridQ (fun _ => 1) (t+4) p =
      9/16 * iter gridQ (fun _ => 1) (t+2) p - 5/1024 * iter gridQ (fun _ => 1) t p := by
  obtain ⟨a,b,_,hc,hs⟩ := grid_pair_two p
  simp only [hs]
  exact normalize_two (fun k => SmallGrid.survival k a b) t (SmallGrid.recurrence t a b hc)

private theorem scaled_grid_power (t : ℕ) (p : GridLive 2) :
    iter (fun a b => 16 * gridQ a b) (fun _ => 1) t p =
      16^t * iter gridQ (fun _ => 1) t p := by
  induction t generalizing p with
  | zero => simp only [iter,pow_zero,one_mul]
  | succ t ih =>
    rw [iter,iter,act,act,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [ih,pow_succ]
    ring

/-- Vector identity for the integer transition counts before normalization. -/
theorem grid_two_identity :
    iter (fun a b : GridLive 2 => 16 * gridQ a b) (fun _ => 1) 4 =
      fun p => 144 * iter (fun a b => 16 * gridQ a b) (fun _ => 1) 2 p - 320 := by
  funext p
  rw [scaled_grid_power, scaled_grid_power]
  have h := grid_two_recurrence p 0
  simp only [Nat.zero_add, show iter gridQ (fun _ => 1) 0 p = 1 from rfl] at h
  linarith only [h]

theorem grid_two_lower (p : GridLive 2) : 5/8 ≤ act gridQ (fun _ => 1) p := by
  obtain ⟨a,b,hab,_,hs⟩ := grid_pair_two p
  change 5/8 ≤ iter gridQ (fun _ => 1) 1 p
  rw [hs, pow_one]
  have h : (10:ℝ) ≤ SmallGrid.survival 1 a b := by exact_mod_cast ten_attempts a b hab
  linarith only [h]

theorem root_two_lower : 5/8 ≤ root 2 := by
  have h := (root_spec (by decide : 0 < 2)).1
  refine h.bound _ (fun _ => 1) (fun _ => zero_le_one)
    ⟨⟨((0,0),(2,2)),by unfold inGrid color; decide⟩,one_ne_zero⟩ ?_
  intro p
  rw [mul_one]
  exact grid_two_lower p

theorem root_two_polynomial : (root 2)^4 = 9/16 * (root 2)^2 - 5/1024 := by
  obtain ⟨w,_,hw⟩ := perron_rows (by decide : 0 < 2)
  have hv (x : State 2) : iter Q live 4 x =
      9/16 * iter Q live 2 x - 5/1024 * iter Q live 0 x := by
    simp only [pull_rows]
    by_cases hx : touch x
    · simp only [pull_hit _ x hx, mul_zero, sub_zero]
    simp only [pull_eq _ x (index x hx) rfl]
    exact grid_two_recurrence _ 0
  have h : avg w (iter Q live 4) =
      9/16 * avg w (iter Q live 2) - 5/1024 * avg w (iter Q live 0) := by
    simp only [avg,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [hv]
    ring
  simpa only [hw,pow_zero,mul_one] using h

private theorem larger_root {r : ℝ} (hl : 5/8 ≤ r)
    (hp : r^4 = 9/16 * r^2 - 5/1024) :
    r = Real.sqrt ((9 + 2 * Real.sqrt 19) / 32) := by
  have hn : 0 ≤ 32*r^2 - 9 := by nlinarith only [hl]
  have hs : (32*r^2 - 9)^2 = (2 * Real.sqrt 19)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 19)]
    linarith only [hp]
  have he := congrArg Real.sqrt hs
  rw [Real.sqrt_sq hn, Real.sqrt_sq (by positivity)] at he
  apply Eq.symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith only [hl])).mpr
  linarith only [he]

theorem root_two : root 2 = Real.sqrt ((9 + 2 * Real.sqrt 19) / 32) :=
  larger_root root_two_lower root_two_polynomial

#print axioms grid_two_recurrence
#print axioms grid_two_identity
#print axioms grid_two_lower
#print axioms root_two_lower
#print axioms root_two_polynomial
#print axioms root_two
end Meeting.Six
