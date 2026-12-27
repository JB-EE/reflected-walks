import TraceNorm

/-! Translation estimates on the spectral representative, including zero shift. -/
noncomputable section
namespace Meeting.Four
open Finset
variable {L : ℕ} [NeZero L]

private theorem lshift {e : Fin L → Grid L → ℂ}
    (he : Orth e) (add : AdditiveMode e) (z : Grid L) {r : ℝ} (hr : 0 ≤ r)
    (b : ∀ i, ‖e i (twiceSite z)-1‖^2 ≤ phaseC * min 1 ((freq i:ℝ)^2*r^2)) :
    ∑ x, ((series e rows (twiceSite (x+z))).re -
      (series e rows (twiceSite x)).re)^2 ≤ 4608 * phaseC * (L:ℝ)^2 * r := by
  apply (energy_shift he add rows z).trans
  simp only [rows, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have est : ∑ i : Fin L, (row i)^2 * ‖e i (twiceSite z)-1‖^2 ≤
      phaseC * (8*12^2*r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (line_shift (L := L) row row_pos row_bound hr)
      phaseC_nonneg)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm phaseC]
    exact mul_le_mul_of_nonneg_left (b i) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left est (by positivity)).trans_eq (by ring)

private theorem pshift (z : Grid L) {r : ℝ} (hr : 0 ≤ r)
    (hx : (freq z.1:ℝ) / L ≤ r) (hy : (freq z.2:ℝ) / L ≤ r) :
    ∑ x, ((series wave plane (twiceSite (x+z))).re -
      (series wave plane (twiceSite x)).re)^2 ≤ 9216 * phaseC * (L:ℝ)^2 * r := by
  have ha : AdditiveMode (wave (L := L)) := by
    intro i x y
    simp only [wave, Prod.fst_add, Prod.snd_add, char1_add]; ring
  apply (energy_shift wave_orth ha plane z).trans
  have est : ∑ i : Grid L, ‖plane i‖^2 * ‖wave i (twiceSite z)-1‖^2 ≤
      (2*phaseC) * (1152*1^2*r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (plane_shift (L := L) coeff coeff_nonneg coeff_bound hr)
      (mul_nonneg (by norm_num) phaseC_nonneg))
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [plane, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [mul_left_comm (2*phaseC)]
    exact mul_le_mul_of_nonneg_left (plane_phase (i,j) z hx hy) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left est (by positivity)).trans_eq (by ring)

def shiftC := 55296 * phaseC

theorem ht_shift (z : Grid L) {r : ℝ} (hr : 0 ≤ r)
    (hx : (freq z.1:ℝ) / L ≤ r) (hy : (freq z.2:ℝ) / L ≤ r) :
    ∑ x, (ht (x+z)-ht x)^2 ≤ shiftC * (L:ℝ)^2 * r := by
  have ex := lshift xorth (fun i x y => char1_add i x.1 y.1) z hr
    (fun i => phase i z.1 hx)
  have ey := lshift yorth (fun i x y => char1_add i x.2 y.2) z hr
    (fun i => phase i z.2 hy)
  have hs (a b c d x y w : ℝ) :
      (a+(b+c)-d-(x+(y+w)-d))^2 ≤ 3 * ((a-x)^2 + (b-y)^2 + (c-w)^2) := by
    nlinarith only [sq_nonneg (a-x-(b-y)), sq_nonneg (a-x-(c-w)), sq_nonneg (b-y-(c-w))]
  simp only [ht_repr]
  refine (sum_le_sum fun _ _ => hs _ _ _ _ _ _ _).trans ?_
  simp only [← mul_sum, sum_add_distrib, shiftC]
  linarith only [ex, ey, pshift z hr hx hy]

#print axioms ht_shift
end Meeting.Four
