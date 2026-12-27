import BoxLipschitz
import JointMass

/-! Convergence on all lower rectangles, including each edge. -/
noncomputable section
namespace Meeting.Box
open Meeting.Place Meeting.Six Filter Topology

private theorem unit_area {a : ℝ} {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun d => (∫ x in (0:ℝ)..1, ramp d (g d) x) / d) (𝓝[>] 0) (𝓝 (cap a)) := by
  have hc : Continuous cap := continuous_const.max (continuous_const.min continuous_id)
  have h := (hc.tendsto a).comp hg
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := h.sub ht
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    rw [le_div_iff₀ (show 0 < d from hd), mul_comm]
    exact (ramp_area hd (g d)).1
  · filter_upwards [self_mem_nhdsWithin] with d hd
    rw [div_le_iff₀ (show 0 < d from hd), mul_comm]
    exact (ramp_area hd (g d)).2

private theorem area_limit {a b : ℝ} {g h : ℝ → ℝ} {u : ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 a)) (hh : Tendsto h (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun d => Real.exp (-u) * integral (test d (g d) (h d)) / d^2)
      (𝓝[>] 0) (𝓝 (Real.exp (-u) * (cap a * cap b))) := by
  refine (((unit_area hg).mul (unit_area hh)).const_mul (Real.exp (-u))).congr' ?_
  exact Eventually.of_forall fun d => by dsimp only; rw [test_area,div_mul_div_comm,← mul_div_assoc, sq]

theorem rectangle_limit {u : ℝ} (hu : 0 ≤ u) (a b : ℝ) :
    Tendsto (testedTail u (rect a b)) atTop (𝓝 (Real.exp (-u) * (cap a * cap b))) := by
  have hd : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ 1 :=
    (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one))
  have profile {d : ℝ} (h : 0 < d ∧ d ≤ 1) (x y : ℝ) :
      Tendsto (fun n => testedTail u (test d x y) n / d^2) atTop
        (𝓝 (Real.exp (-u) * integral (test d x y) / d^2)) := by
    obtain ⟨hl,hb⟩ := test_ok h.1 h.2 x y
    exact (joint_profile_limit hu hl hb).div_const _
  rw [tendsto_order]
  constructor
  · intro c hc
    have h := area_limit (a := a) (b := b) (u := u) tendsto_const_nhds tendsto_const_nhds
    obtain ⟨d,h₁,h₂⟩ := (hd.and (h.eventually (lt_mem_nhds hc))).exists
    filter_upwards [(profile h₁ a b).eventually (lt_mem_nhds h₂)] with n hn
    apply lt_of_lt_of_le hn
    have e := tail_mono (fun x y => (brackets h₁.1 a b x y).1) u n
    rw [tail_mul, mul_comm] at e
    exact (div_le_iff₀ (by have := h₁.1; positivity)).mpr e
  · intro c hc
    have hs (x : ℝ) : Tendsto (fun d => x+d) (𝓝[>] 0) (𝓝 x) := by
      have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [add_zero] using ht.const_add x
    have h := area_limit (u := u) (hs a) (hs b)
    obtain ⟨d,h₁,h₂⟩ := (hd.and (h.eventually (gt_mem_nhds hc))).exists
    filter_upwards [(profile h₁ (a+d) (b+d)).eventually (gt_mem_nhds h₂)] with n hn
    apply lt_of_le_of_lt _ hn
    have e := tail_mono (fun x y => (brackets h₁.1 a b x y).2) u n
    rw [tail_mul, mul_comm] at e
    exact (le_div_iff₀ (by have := h₁.1; positivity)).mpr e

#print axioms rectangle_limit
end Meeting.Box
