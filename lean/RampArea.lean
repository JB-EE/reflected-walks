import Place

/-!
# Area of a clipped linear ramp

On the unit interval the ramp has height d up to cap (a-d)
and vanishes beyond cap a. Its transition has width at most d.
-/

noncomputable section
namespace Meeting.Box
open MeasureTheory intervalIntegral

def cap (a : ℝ) := max 0 (min 1 a)

def ramp (d a x : ℝ) := min d (max 0 (a-x))

theorem ramp_area {d : ℝ} (hd : 0 < d) (a : ℝ) :
    d * (cap a - d) ≤ (∫ x in (0:ℝ)..1, ramp d a x) ∧
    (∫ x in (0:ℝ)..1, ramp d a x) ≤ d * cap a := by
  have low (b : ℝ) : 0 ≤ cap b := le_max_left _ _
  have high (b : ℝ) : cap b ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have cont : Continuous (ramp d a) :=
    continuous_const.min (continuous_const.max (continuous_const.sub continuous_id))
  have hi (u v : ℝ) : IntervalIntegrable (ramp d a) volume u v :=
    cont.intervalIntegrable _ _
  have cut (b : ℝ) := integral_add_adjacent_intervals (hi 0 b) (hi b 1)
  have width : cap a - d ≤ cap (a-d) := by
    rw [sub_le_iff_le_add, cap]
    refine max_le (add_nonneg (low _) hd.le) ?_
    have h : min 1 a - d ≤ min 1 (a-d) :=
      le_min ((sub_le_self _ hd.le).trans (min_le_left _ _))
        (sub_le_sub_right (min_le_right _ _) _)
    exact sub_le_iff_le_add.mp (h.trans (le_max_right _ _))
  constructor
  · rw [← cut (cap (a-d))]
    refine (mul_le_mul_of_nonneg_left width hd.le).trans (le_add_of_le_of_nonneg ?_ ?_)
    · have h : (∫ _x in (0:ℝ)..cap (a-d), d) ≤ ∫ x in (0:ℝ)..cap (a-d), ramp d a x := by
        apply integral_mono_on_of_le_Ioo (low _) intervalIntegrable_const (hi _ _)
        intro x hx
        have ha := (lt_max_iff.mp hx.2).resolve_left (not_lt.mpr hx.1.le)
        have hx' : x < a-d := ha.trans_le (min_le_right _ _)
        exact le_min le_rfl (le_max_of_le_right (by linarith only [hx']))
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm d] using h
    · exact integral_nonneg_of_forall (high _) (fun _ => le_min hd.le (le_max_left _ _))
  · rw [← cut (cap a)]
    have h : (∫ x in (0:ℝ)..cap a, ramp d a x) ≤ ∫ _x in (0:ℝ)..cap a, d :=
      integral_mono_on (low _) (hi _ _) intervalIntegrable_const (fun _ _ => min_le_left _ _)
    have z : (∫ x in cap a..1, ramp d a x) ≤ ∫ _x in cap a..1, (0:ℝ) := by
      apply integral_mono_on_of_le_Ioo (high _) (hi _ _) intervalIntegrable_const
      intro x hx
      have ha : min 1 a < x := (le_max_right _ _).trans_lt hx.1
      have hx' := (min_lt_iff.mp ha).resolve_left (not_lt.mpr hx.2.le)
      exact min_le_of_right_le (max_le le_rfl (sub_nonpos.mpr hx'.le))
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_zero, add_zero, mul_comm d] using
      add_le_add h z

#print axioms ramp_area
end Meeting.Box
