import VarFold

/-!
# Spectral radius of the actual grid matrix

The Perron vector has positive mass on a live fiber. Its fiber averages
therefore give a nonzero grid eigenvector. Lifting a subsolution shows
that no grid eigenvalue can have larger modulus.
-/

noncomputable section
namespace Meeting.Six
open Finset ReflectedWalks.Images ReflectedWalks.UniformHits
open ReflectedWalks.Projection ReflectedWalks.Parity Meeting.Torus Meeting.Four Meeting.Three
open Folding
variable {n : ℕ} (hn : 0 < n)

theorem IsRadius.unique {X : Type} [Fintype X] {P : X → X → ℝ} {r s : ℝ}
    (h : IsRadius P r) (k : IsRadius P s) (hp : ∀ x y, 0 ≤ P x y) : r = s := by
  obtain ⟨f,hf,hfe⟩ := h.eigen
  obtain ⟨g,hg,hge⟩ := k.eigen
  exact le_antisymm ((le_abs_self r).trans (k.real_le hp _ _ hf hfe))
    ((le_abs_self s).trans (h.real_le hp _ _ hg hge))

private theorem corner_live : ¬ touch (corner hn) := by
  simp only [touch, meeting, decide_eq_true_eq, corner, origin, antipode, project,
    ReflectedWalks.Images.fold, Prod.mk.injEq]
  omega

include hn in
private theorem edge_pos : ∃ x y : State n, 0 < Q x y := by
  let d : Move := (.east, .east)
  let y := stepState d (corner hn)
  have hy : ¬ touch y := by
    simp only [touch, meeting, decide_eq_true_eq, y, stepState, move, d, torusStep,
      corner, origin, antipode, project, ReflectedWalks.Images.fold, Prod.mk.injEq]
    omega
  refine ⟨corner hn, y, ?_⟩
  rw [Q, if_neg (corner_live hn), if_neg hy, transition]
  apply div_pos _ (by norm_num)
  apply Nat.cast_pos.mpr
  apply List.length_pos_of_mem (a := d)
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨mem_pairs.mpr (by simp [dirs,d]),rfl⟩

theorem stationary_mean_pos : 0 < mean (stationaryLaw hn) := by
  have he (x : State n) : 0 ≤ e hn x :=
    sum_nonneg (s := univ) fun y _ => (pointLaw hn x).vpos y
  have h : 0 < e hn (corner hn) := by
    rw [e_poisson hn, if_neg (corner_live hn)]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (sum_nonneg fun y _ => mul_nonneg (transition_pos _ y) (he y))
  have hu : 0 < uniform (corner hn) := by
    rw [uniform_mass hn]
    have := sites_pos hn
    unfold unitMass
    positivity
  rw [← e_uniform hn]
  exact sum_pos' (fun i _ => mul_nonneg ((stationaryLaw hn).initial i) (he i))
    ⟨corner hn, mem_univ _, mul_pos hu h⟩

include hn in
theorem radius_pos {r : ℝ} (hr : IsRadius (Q (n := n)) r) : 0 < r := by
  obtain ⟨x,y,hxy⟩ := edge_pos hn
  obtain ⟨s,hs,hm,_⟩ := Rayleigh.perron_pair Q q0 qs x
  rw [hr.unique hs q0]
  have h : 0 < Rayleigh.form (Q (n := n)) (fun _ => 1) := by
    simp only [Rayleigh.form, act, mul_one, one_mul]
    exact sum_pos' (fun i _ => sum_nonneg fun j _ => q0 i j)
      ⟨x, mem_univ _, sum_pos' (fun j _ => q0 x j) ⟨y, mem_univ _, hxy⟩⟩
  exact pos_of_mul_pos_left (h.trans_le (hm _))
    (sum_nonneg (s := univ) fun _ _ => sq_nonneg _)

include hn in
/-- The radius on the full same-color torus equals the radius of the live
ordered same-color pairs on the reflected grid. -/
theorem grid_radius {r : ℝ} (hr : IsRadius (Q (n := n)) r) :
    IsRadius (gridQ (n := n)) r := by
  obtain ⟨s,hs,_,_,w,hw,hw1,he⟩ := perron hn (stationary_mean_pos hn)
  have hrs := hr.unique hs q0
  subst s
  have hrp := radius_pos hn hr
  have hne : ∃ x, w x ≠ 0 := by
    by_contra hh
    push_neg at hh
    simp [hh] at hw1
  obtain ⟨x,hx⟩ := hne
  have hlive : ¬ touch x := by
    intro h
    have h₁ := he x
    simp only [act, Q, if_pos h, zero_mul, sum_const_zero] at h₁
    exact mul_ne_zero hrp.ne' hx h₁.symm
  let p := index x hlive
  have hp : 0 < avg (fiber p) w := by
    refine sum_pos' (fun i _ => mul_nonneg (fiber_nonneg p i) (hw i))
      ⟨x, mem_univ _, ?_⟩
    rw [fiber_eq, if_pos (show viewPair x = p.val from rfl), one_mul]
    exact lt_of_le_of_ne (hw x) hx.symm
  exact ⟨⟨push w, ⟨p, (div_pos hp (mass_pos hn p)).ne'⟩, push_eigen hn he⟩, upper hn hr⟩

theorem grid_perron :
    ∃ r : ℝ, IsRadius (gridQ (n := n)) r ∧ IsRadius (Q (n := n)) r ∧
      0 < r ∧ r < 1 ∧ 1 - 1 / mean (stationaryLaw hn) ≤ r := by
  obtain ⟨r,hr,hl,hu,_⟩ := perron hn (stationary_mean_pos hn)
  exact ⟨r, grid_radius hn hr, hr, radius_pos hn hr, hu, hl⟩

include hn in
theorem grid_radius_iff {r : ℝ} :
    IsRadius (gridQ (n := n)) r ↔ IsRadius (Q (n := n)) r := by
  refine ⟨?_, grid_radius hn⟩
  intro hr
  obtain ⟨s,hg,hq,_⟩ := grid_perron hn
  rw [hr.unique hg gridQ_nonneg]
  exact hq

#print axioms IsRadius.unique
#print axioms stationary_mean_pos
#print axioms radius_pos
#print axioms grid_radius
#print axioms grid_perron
#print axioms grid_radius_iff
end Meeting.Six
