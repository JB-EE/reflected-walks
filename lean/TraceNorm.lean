import FreqBound

/-! Parseval bounds for the actual Fourier coefficients of K. -/
noncomputable section
namespace Meeting.Four
open Finset
variable {L : ℕ}

def row (i : Fin L) := ∑ j : Fin L, coeff i j

theorem row_pos (i : Fin L) : 0 ≤ row i := sum_nonneg (fun _ _ => coeff_nonneg _ _)
theorem row_bound (i : Fin L) : row i ≤ 12/(1+(freq i:ℝ)) := by
  simpa only [mul_one] using line_sum zero_le_one coeff coeff_bound i

def rows (i : Fin L) : ℂ := row i
def plane (i : Grid L) : ℂ := coeff i.1 i.2

theorem row_sq : ∑ i : Fin L, ‖rows i‖^2 ≤ 1152 := by
  simp only [rows, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (line_sq _ row_pos row_bound).trans (by norm_num)

theorem coeff_sq : ∑ i : Grid L, ‖plane i‖^2 ≤ 576 := by
  rw [Fintype.sum_prod_type]
  simp only [plane, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (plane_sq _ coeff_nonneg coeff_bound).trans (by norm_num)

variable [NeZero L]

theorem K_sq : ∑ a : Grid L, (K a)^2 ≤ 576 * (L:ℝ)^2 := by
  have h (x : ℂ) : x.re^2 ≤ ‖x‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg x.im]
  refine (sum_le_sum fun x _ => h (series wave plane x)).trans ?_
  rw [parseval wave_orth]
  simp only [Grid, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left coeff_sq (by positivity)).trans_eq (by ring)

theorem K_lines (x : Grid L) :
    K (x.1, 0) = (series xwave rows x).re ∧
    K (0, x.2) = (series ywave rows x).re := by
  have z (i : Fin L) : char1 i 0 = 1 := by simp [char1, AddChar.map_zero_eq_one]
  have symm (i j : Fin L) : coeff i j = coeff j i := by unfold coeff; rw [add_comm]
  constructor
  · simp only [K, series, Fintype.sum_prod_type, wave, z, mul_one, xwave, rows, row,
      Complex.ofReal_sum, sum_mul]
  · simp only [K, series, Fintype.sum_prod_type, wave, z, one_mul, ywave, rows, row,
      Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
    simp only [symm]

theorem ht_repr (x : Grid L) : ht x =
    (series xwave rows (twiceSite x)).re +
    ((series ywave rows (twiceSite x)).re + (series wave plane (twiceSite x)).re)
    - 3 / (2 * (L:ℝ)^2) := by
  rw [← (K_lines (twiceSite x)).1, ← (K_lines (twiceSite x)).2]
  rfl

private theorem four_sq (a b c d : ℝ) :
    (a+(b+c)-d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  nlinarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a+d),
    sq_nonneg (b-c), sq_nonneg (b+d), sq_nonneg (c+d)]

theorem ht_sq : ∑ x : Grid L, (ht x)^2 ≤ 46096 * (L:ℝ)^2 := by
  have hd : (3/(2*(L:ℝ)^2))^2 ≤ 4 := by
    have h : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    have h' : 3/(2*(L:ℝ)^2) ≤ 2 := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith
    exact (pow_le_pow_left₀ (by positivity) h' 2).trans (by norm_num)
  simp only [ht_repr]
  refine (sum_le_sum fun x _ => four_sq _ _ _ _).trans ?_
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Grid, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_left (row_sq (L := L)) (by positivity : 0 ≤ 4*(L:ℝ)^2)
  have p := mul_le_mul_of_nonneg_left (coeff_sq (L := L)) (by positivity : 0 ≤ 4*(L:ℝ)^2)
  nlinarith only [(energy xorth rows).trans h, (energy yorth rows).trans h,
    (energy wave_orth plane).trans p, mul_le_mul_of_nonneg_left hd (sq_nonneg (L:ℝ))]

#print axioms K_sq
#print axioms ht_repr
#print axioms ht_sq
end Meeting.Four
