import Alt3
/-! Comparison of the discrete lattice symbol with its quadratic part. -/
noncomputable section
namespace Meeting.Three
open Real Finset

def side (n : ℕ) : ℝ := 2 * (n:ℝ)
def angle (n : ℕ) (i : ℤ) := π * |(i:ℝ)| / side n
def part (n : ℕ) (i : ℤ) := (side n * sin (angle n i))^2
def weight (n : ℕ) (p : ℤ × ℤ) := 1 / (part n p.1 + part n p.2)
def rect (n : ℕ) : Finset ℤ := Icc (-(n:ℤ)) ((n:ℤ)-1)
def osc (n : ℕ) (p : ℤ × ℤ) := ch p * weight n p
def spectralAlt (n : ℕ) := ∑ p ∈ rect n ×ˢ rect n, osc n p

variable {n : ℕ}

theorem side_pos (hn : 0 < n) : 0 < side n := by unfold side; positivity

theorem angle_range (hn : 0 < n) (i : ℤ) (hi : |i| ≤ (n:ℤ)) :
    0 ≤ angle n i ∧ angle n i ≤ π/2 := by
  have hp := side_pos hn
  have hb : |(i:ℝ)| ≤ n := by exact_mod_cast hi
  unfold angle
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_⟩
  unfold side
  linarith only [mul_le_mul_of_nonneg_left hb pi_pos.le]

theorem part_pos (n : ℕ) (i : ℤ) : 0 ≤ part n i := sq_nonneg _

theorem part_mono (hn : 0 < n) (i j : ℤ) (h : |i| ≤ |j|) (hj : |j| ≤ (n:ℤ)) :
    part n i ≤ part n j := by
  have a := angle_range hn i (h.trans hj)
  have b := angle_range hn j hj
  have hp := side_pos hn
  have l : angle n i ≤ angle n j := by
    unfold angle
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast h) pi_pos.le) hp.le
  apply pow_le_pow_left₀ (mul_nonneg hp.le (sin_nonneg_of_nonneg_of_le_pi a.1
    (a.2.trans (by linarith [pi_pos]))))
  exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [a.1,pi_pos]) b.2 l) hp.le

theorem part_lower (hn : 0 < n) (i : ℤ) (hi : |i| ≤ (n:ℤ)) :
    4 * (i:ℝ)^2 ≤ part n i := by
  have h := angle_range hn i hi
  have hp := side_pos hn
  have e : 2 * |(i:ℝ)| ≤ side n * sin (angle n i) := by
    have k := mul_le_mul_of_nonneg_left (mul_le_sin h.1 h.2) hp.le
    refine le_trans (le_of_eq ?_) k
    unfold angle
    have := pi_pos
    field_simp
    ring
  have he := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow, sq_abs] at he
  norm_num at he
  exact he

private theorem defect {x : ℝ} (hx : 0 ≤ x) : x^2 - sin x ^ 2 ≤ x^4 := by
  by_cases hz : x = 0
  · simp [hz]
  rcases le_total x 1 with hl|hl
  · have hp := sin_gt_sub_cube (lt_of_le_of_ne hx (Ne.symm hz)) hl
    have h : 0 ≤ x - x^3 / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith) hx]
    nlinarith only [pow_le_pow_left₀ h hp.le 2, sq_nonneg (x^3), sq_nonneg (x^2)]
  · nlinarith [sq_nonneg (sin x), mul_le_mul_of_nonneg_right (show 1 ≤ x^2 by nlinarith)
      (sq_nonneg x)]

theorem part_error (hn : 0 < n) (i : ℤ) :
    0 ≤ π^2*(i:ℝ)^2 - part n i ∧
    (π^2*(i:ℝ)^2 - part n i) * side n ^ 2 ≤ (π^2*(i:ℝ)^2)^2 := by
  have h := side_pos hn
  have eq : π^2*(i:ℝ)^2 = (side n * angle n i)^2 := by
    unfold angle
    rw [mul_div_cancel₀ _ h.ne', mul_pow, sq_abs]
  rw [eq, part]
  have a := defect (x := angle n i) (by unfold angle; positivity)
  constructor
  · rw [mul_pow, mul_pow, ← mul_sub]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr sin_sq_le_sq)
  · linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ side n ^ 4 by positivity)]

private theorem reciprocal {X Y H P : ℝ} (hH : 0 < H)
    (hx : 0 < X) (hxy : X ≤ Y) (hup : Y ≤ P*X)
    (hb : (Y-X)*H ≤ Y^2) : |1/X - 1/Y| ≤ P/H := by
  have hy := hx.trans_le hxy
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hx hxy))]
  rw [show 1/X - 1/Y = (Y-X)/(X*Y) by field_simp]
  apply (div_le_div_iff₀ (by positivity) hH).mpr
  exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hup hy.le])

theorem weight_error (hn : 0 < n) (i j : ℤ) (hi : |i| ≤ (n:ℤ)) (hj : |j| ≤ (n:ℤ)) :
    |weight n (i,j) - w (i,j) / π^2| ≤ π^2 / side n ^ 2 := by
  have hp := side_pos hn
  by_cases hz : i=0 ∧ j=0
  · obtain ⟨rfl,rfl⟩ := hz
    simp [weight, part, angle, w]
    positivity
  have hh : 0 < (i:ℝ)^2 + (j:ℝ)^2 := by
    by_cases hi' : i = 0
    · have : j ≠ 0 := by tauto
      positivity
    positivity
  have hx := part_lower hn i hi
  have hy := part_lower hn j hj
  have ax := part_error hn i
  have ay := part_error hn j
  unfold weight w
  dsimp only
  rw [div_div, mul_comm _ (π^2)]
  refine reciprocal (by positivity) (by linarith) ?_ ?_ ?_
  · linarith only [ax.1,ay.1]
  · exact mul_le_mul_of_nonneg_left (by linarith only [hx, hy, hh]) (sq_nonneg _)
  · linarith only [ax.2, ay.2, mul_nonneg (sq_nonneg (π^2)) (mul_nonneg (sq_nonneg (i:ℝ))
      (sq_nonneg (j:ℝ)))]

#print axioms part_lower
#print axioms part_mono
#print axioms part_error
#print axioms weight_error
end Meeting.Three
