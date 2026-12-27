import Spectral
import Bridge

/-!
# Exact survival and mean on the three-by-three grid

Normalize integer path counts by the number of histories. The tail sum
already established for the full walk justifies summing the recurrence.
-/
noncomputable section
namespace Meeting.Six
open Finset Meeting.Four Meeting.Torus Meeting.Three Reflected ReflectedWalks

theorem S_sum {n : ℕ} (hn : 0 < n) : HasSum (S n) (E0 n) := by
  rw [e_actual hn, e_corners]
  exact (mean_tail (cornersLaw hn)).congr_fun (s_actual hn)

theorem S_shift {n : ℕ} (hn : 0 < n) (k : ℕ) :
    HasSum (fun t => S n (t + k)) (E0 n - ∑ i ∈ range k, S n i) := by
  rw [hasSum_nat_add_iff, sub_add_cancel]
  exact S_sum hn

theorem S_two_count (t : ℕ) :
    S 2 t = (SmallGrid.corners (SmallGrid.survival t) : ℝ) / 16^t := by
  rw [s_actual (by decide : 0 < 2), survival_corners_folded, Bridge.corners_eq]
  rfl

theorem S_two_initial :
    S 2 0 = 1 ∧ S 2 1 = 1 ∧ S 2 2 = 23/32 ∧ S 2 3 = 9/16 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := SmallGrid.initial_counts
  norm_num [S_two_count,h₀,h₁,h₂,h₃]

theorem normalize_two (c : ℕ → ℕ) (t : ℕ)
    (h : c (t+4) + 320 * c t = 144 * c (t+2)) :
    (c (t+4) : ℝ) / 16^(t+4) =
      9/16 * ((c (t+2) : ℝ) / 16^(t+2)) - 5/1024 * ((c t : ℝ) / 16^t) := by
  have hc : (c (t+4) : ℝ) + 320 * (c t : ℝ) = 144 * (c (t+2) : ℝ) := by
    exact_mod_cast h
  rw [pow_add, pow_add, eq_sub_iff_add_eq.mpr hc]
  field_simp
  ring

theorem S_two_recurrence (t : ℕ) :
    S 2 (t+4) = 9/16 * S 2 (t+2) - 5/1024 * S 2 t := by
  simp only [S_two_count]
  exact normalize_two (fun k => SmallGrid.corners (SmallGrid.survival k)) t
    (SmallGrid.corner_recurrence t)

theorem E0_two : E0 2 = 736/151 := by
  have hn : 0 < 2 := by decide
  have h := (S_shift hn 4).unique
    ((((S_shift hn 2).mul_left (9/16)).sub ((S_sum hn).mul_left (5/1024))).congr_fun
      S_two_recurrence)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := S_two_initial
  norm_num [sum_range_succ,h₀,h₁,h₂,h₃] at h
  linarith only [h]

#print axioms S_sum
#print axioms S_shift
#print axioms S_two_count
#print axioms S_two_initial
#print axioms S_two_recurrence
#print axioms E0_two
end Meeting.Six
