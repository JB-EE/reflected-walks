import PlaceRate
import Survival

/-!
# The joint limit in bounded Lipschitz tests

The time event is strict survival past the scaled threshold. The
location test is evaluated on the folded meeting site. The value at
grid size zero is a convention to obtain a sequence indexed by ℕ.
-/

noncomputable section
namespace Meeting.Six
open Meeting.Place Filter Topology

def testedTail (u : ℝ) (f : ℝ → ℝ → ℝ) (n : ℕ) :=
  if hn : 0 < n then jointAt hn f (clock u n) else 0

/-- The uniform rate for every fixed nonnegative scaled time. -/
theorem joint_profile {u : ℝ} (hu : 0 ≤ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : ℝ → ℝ → ℝ,
      Lip f → Bounded f →
        |testedTail u f n - Real.exp (-u) * integral f| ≤ C / Real.log n := by
  rcases hu.eq_or_lt with he|hp
  · subst u
    obtain ⟨C,hC,h⟩ := joint_rate_zero
    refine ⟨C,hC,?_⟩
    filter_upwards [h, eventually_gt_atTop 0] with n h' hn
    intro f hf hb
    simpa [testedTail, hn, clock] using h' hn f hf hb
  obtain ⟨C,hC,h⟩ := joint_rate hp (survival_leading hp) small_V
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n h' hn
  intro f hf hb
  rw [testedTail, dif_pos hn]
  exact h' hn f hf hb

/-- The limiting test value factors into the exponential tail and the
uniform integral, including the marginal at time zero. -/
theorem joint_profile_limit {u : ℝ} (hu : 0 ≤ u) {f : ℝ → ℝ → ℝ}
    (hf : Lip f) (hb : Bounded f) :
    Tendsto (testedTail u f) atTop (𝓝 (Real.exp (-u) * integral f)) := by
  obtain ⟨C,_,h⟩ := joint_profile hu
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hl.const_div_atTop C)
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs]
  exact hn f hf hb

#print axioms joint_profile
#print axioms joint_profile_limit
end Meeting.Six
