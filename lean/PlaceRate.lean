import PlaceLimit
import WalkRec

/-!
# Joint exponential and uniform profile

At every fixed positive time the error is uniform over the entire
bounded Lipschitz class. At time zero opposite corners are distinct,
so the estimate for the meeting location alone already suffices.
-/

noncomputable section
namespace Meeting.Six
open Filter Topology Meeting.Place Meeting.Three Meeting.Four Meeting.Torus Meeting.Seven
open ReflectedWalks.Images ReflectedWalks.UniformHits ReflectedWalks.Parity
open scoped Real

private theorem joint_product_rate {u A : ℝ} (hu : 0 < u)
    (hs : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |S n ⌊u*(n:ℝ)^2*Real.log n/π⌋₊ - Real.exp (-u)| ≤ C/Real.log n)
    (ha : 0 < A)
    (hV : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, 0 < M hn ∧ V n/M hn ≤ A/Real.log n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ f : ℝ → ℝ → ℝ,
      Lip f → Bounded f →
      |jointAt hn f ⌊u*(n:ℝ)^2*Real.log n/π⌋₊ - Real.exp (-u)*integral f| ≤
        C/Real.log n := by
  obtain ⟨K,hK,hk⟩ := joint_factor_from_bounds hu ha hV
  obtain ⟨D,hD,hd⟩ := hs
  refine ⟨K+D, add_pos hK hD, ?_⟩
  filter_upwards [hk,hd] with n hprod htime
  intro hn f hf hb
  rw [s_actual hn] at htime
  rw [add_div]
  refine (abs_sub_le _ _ _).trans (add_le_add (hprod hn f hf hb) ?_)
  rw [← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb.integral_abs).trans htime

theorem joint_rate {u : ℝ} (hu : 0 < u)
    (hs : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |S n ⌊u*(n:ℝ)^2*Real.log n/π⌋₊ - Real.exp (-u)| ≤ C/Real.log n)
    (hV : ∀ᶠ n : ℕ in atTop, 0 < M0 n ∧ V n/M0 n ≤ 10000/Real.log n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ f : ℝ → ℝ → ℝ,
      Lip f → Bounded f →
      |jointAt hn f ⌊u*(n:ℝ)^2*Real.log n/π⌋₊ - Real.exp (-u)*integral f| ≤
        C/Real.log n := by
  apply joint_product_rate hu hs (by norm_num : (0:ℝ) < 10000)
  filter_upwards [hV] with n hn
  intro h
  rwa [← m_actual h]

/-- The leading stationary mean already supplies a suitable bound on V/M. -/
theorem joint_rate_of_survival {u : ℝ} (hu : 0 < u)
    (hs : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |S n ⌊u*(n:ℝ)^2*Real.log n/π⌋₊ - Real.exp (-u)| ≤ C/Real.log n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ f : ℝ → ℝ → ℝ,
      Lip f → Bounded f →
      |jointAt hn f ⌊u*(n:ℝ)^2*Real.log n/π⌋₊ - Real.exp (-u)*integral f| ≤
        C/Real.log n :=
  joint_product_rate hu hs (by positivity : 0 < 2000*π) joint_factor_size

theorem jointAt_zero {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ → ℝ) :
    jointAt hn f 0 = avg (cornersLaw hn).w (fun x => eval f (firstSite x)) := by
  have h : ¬ touch (corner hn) := by
    simp only [touch, meeting, decide_eq_true_eq, corner, origin, antipode,
      project, fold, Prod.mk.injEq]
    omega
  rw [jointAt_iter, iter, if_neg h, J_corners]

theorem joint_rate_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ f : ℝ → ℝ → ℝ,
      Lip f → Bounded f → |jointAt hn f 0 - integral f| ≤ C/Real.log n := by
  refine ⟨placeC, placeC_pos, ?_⟩
  filter_upwards [eventually_gt_atTop 1] with n hn'
  intro hn f hf _
  rw [jointAt_zero]
  exact (place hn' hf).2

#print axioms joint_rate
#print axioms joint_rate_of_survival
#print axioms jointAt_zero
#print axioms joint_rate_zero
end Meeting.Six
