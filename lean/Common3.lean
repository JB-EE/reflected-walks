import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer square sums, with the origin assigned weight zero. -/
noncomputable section
namespace Meeting.Three
open Finset

def signZ (i : ℤ) : ℝ := if i % 2 = 0 then 1 else -1
def ch (p : ℤ × ℤ) := signZ p.1 * signZ p.2
def w (p : ℤ × ℤ) : ℝ := 1 / ((p.1:ℝ)^2 + (p.2:ℝ)^2)
def box (M : ℕ) : Finset (ℤ × ℤ) := Icc (-(M:ℤ)) (M:ℤ) ×ˢ Icc (-(M:ℤ)) (M:ℤ)
def S (M : ℕ) : ℝ := ∑ p ∈ box M, w p
def A (M : ℕ) : ℝ := ∑ p ∈ box M, ch p * w p

theorem signZ_abs (i : ℤ) : |signZ i| = 1 := by unfold signZ; split <;> simp
theorem signZ_succ (i : ℤ) : signZ (i+1) = -signZ i := by
  unfold signZ
  split <;> split <;> norm_num
  all_goals omega
theorem ch_abs (p : ℤ × ℤ) : |ch p| = 1 := by simp [ch, abs_mul, signZ_abs]
#print axioms signZ_succ
end Meeting.Three
