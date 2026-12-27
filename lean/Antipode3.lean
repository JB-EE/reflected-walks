import Cutoff3
import Index3
import Tail3

/-! The antipodal Green function on the even-parity torus. -/
noncomputable section
namespace Meeting.Three
open Finset Real

def antiC : ℝ := 2 * (21 + 9*π^2 + (11+π)/π^2)

theorem antipode_bound {n : ℕ} [NeZero (2*n)] (hn : 1 < n) :
    |Four.green n n n + Real.log 2 / π| ≤ antiC / Real.sqrt n := by
  have hn0 : 0 < n := by omega
  have hm := Nat.sqrt_pos.mpr hn0
  have hl := Nat.sqrt_lt_self hn
  obtain ⟨a,b⟩ := abs_le.mp (quadratic_sum hm)
  obtain ⟨c,d⟩ := abs_le.mp (compare_box hm hl (Nat.sqrt_le n))
  obtain ⟨e,f⟩ := abs_le.mp (spectral_tail hm hl)
  have hc : 1/(2*side n^2) ≤ 1/(n.sqrt:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    unfold side
    have hr : (n.sqrt:ℝ) ≤ n := by exact_mod_cast hl.le
    have hp : (1:ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith
  have hp2 : (0:ℝ) ≤ 1/(2*side n^2) := by unfold side; positivity
  rw [antipode_exact hn0]
  refine le_trans (b := (21 + 9*π^2 + (11+π)/π^2)/(n.sqrt:ℝ)) ?_ ?_
  · rw [abs_le]
    simp only [div_eq_mul_inv] at a b c d e f hc hp2 ⊢
    constructor <;> linarith only [a,b,c,d,e,f,hc,hp2]
  unfold antiC
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left (floor_sqrt hn0)
    (show 0 ≤ 21 + 9*π^2 + (11+π)/π^2 by positivity)]

#print axioms antipode_bound
end Meeting.Three
