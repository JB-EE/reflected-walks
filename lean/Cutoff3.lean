import Diamond3
import Shell3
import Lattice3

/-! The homogeneous sum is evaluated by a finite dilation identity.
No summation order on the infinite checkerboard is needed. -/
noncomputable section
namespace Meeting.Three
open Finset Real
variable {M n : ℕ}

theorem checkerboard (hm : 0 < M) :
    |A M + π * Real.log 2| ≤ (11+π)/(M:ℝ) := by
  obtain ⟨a,b⟩ := abs_le.mp (diamond_bound M hm)
  obtain ⟨c,d⟩ := abs_le.mp (shell_gap M hm)
  rw [abs_le]
  simp only [div_eq_mul_inv] at a b c d ⊢
  constructor <;> linarith only [a,b,c,d]

theorem quadratic_sum (hm : 0 < M) :
    |A M / π^2 + Real.log 2 / π| ≤ ((11+π)/π^2)/(M:ℝ) := by
  have := pi_pos
  rw [show A M / π^2 + Real.log 2 / π = (A M + π*Real.log 2)/π^2 by
    field_simp; ring, abs_div, abs_of_pos (show 0 < π^2 by positivity), div_right_comm]
  exact div_le_div_of_nonneg_right (checkerboard hm) (sq_nonneg _)

theorem box_count (M : ℕ) : (box M).card = (2*M+1)^2 := by
  rw [box, card_product, Int.card_Icc, sq]
  congr 1 <;> omega

theorem compare_box (hm : 0 < M) (hlt : M < n) (hsq : M*M ≤ n) :
    |(∑ p ∈ box M, osc n p) - A M / π^2| ≤ (9*π^2) / (M:ℝ) := by
  have hn := hm.trans hlt
  have hM : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have hsq' : (M:ℝ)^2 ≤ n := by rw [sq]; exact_mod_cast hsq
  have hmn : (M:ℝ) ≤ n := by exact_mod_cast hlt.le
  have point (p : ℤ × ℤ) (h : p ∈ box M) :
      |osc n p - ch p * w p / π^2| ≤ π^2 / side n ^ 2 := by
    rcases p with ⟨i,j⟩
    simp only [box, mem_product, mem_Icc] at h
    rw [osc, mul_div_assoc, ← mul_sub, abs_mul, ch_abs, one_mul]
    exact weight_error hn i j (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  rw [A, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum point).trans ?_)
  rw [sum_const, nsmul_eq_mul, box_count]
  push_cast
  have h0 : (2*(M:ℝ) + 1)^2 ≤ 9 * (n:ℝ) := by
    nlinarith only [hM,hsq',sq_nonneg ((M:ℝ)-1)]
  refine (mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ π^2 / side n ^ 2)).trans ?_
  rw [show 9 * (n:ℝ) * (π^2 / side n ^ 2) = (9*π^2)/(4*(n:ℝ)) by
    unfold side; field_simp; ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem floor_sqrt (hn : 0 < n) : Real.sqrt n ≤ 2 * (n.sqrt:ℝ) := by
  have a : Real.sqrt n ≤ (n.sqrt:ℝ) + 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩
  have h : 1 ≤ (n.sqrt:ℝ) := by exact_mod_cast (Nat.sqrt_pos.mpr hn)
  linarith

#print axioms checkerboard
#print axioms quadratic_sum
#print axioms compare_box
#print axioms floor_sqrt
end Meeting.Three
