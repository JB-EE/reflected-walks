import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod

/-!
# Discrete Fourier bounds for the lines and plane in Section 4

Signed frequency representatives have multiplicity at most two at each
absolute value. A telescoping bound handles every translation scale,
including zero. For the plane we use a product majorant, avoiding lattice
point asymptotics entirely.
-/

noncomputable section
namespace Meeting.Four
open Finset
variable {L : ℕ}

/-- Absolute value of a shortest frequency representative, with no
choice of sign at the Nyquist frequency. -/
def freq (j : Fin L) : ℕ := min j.val (L - j.val)

theorem freq_sum (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (L : ℕ) :
    ∑ j : Fin L, f (freq j) ≤ 2 * ∑ j ∈ range (L+1), f j := by
  calc
    _ = ∑ j ∈ range L, f (min j (L-j)) :=
      Fin.sum_univ_eq_sum_range (fun j => f (min j (L-j))) L
    _ ≤ ∑ j ∈ range (L+1), f (min j (L-j)) := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (hf _)
    _ ≤ ∑ j ∈ range (L+1), (f j + f (L-j)) := by
      apply sum_le_sum
      intro j _
      rcases le_total j (L-j) with hj|hj
      · rw [min_eq_left hj]
        exact le_add_of_nonneg_right (hf _)
      · rw [min_eq_right hj]
        exact le_add_of_nonneg_left (hf _)
    _ = _ := by rw [sum_add_distrib, sum_flip, two_mul]

private theorem line_point {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 / (1+x^2+y^2) ≤ 6 * (1/(1+x+y) - 1/(1+x+(y+1))) := by
  have h : (1+x+y)*(1+x+(y+1)) ≤ 6*(1+x^2+y^2) := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (x-1), sq_nonneg (y-1)]
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

/-- The one-dimensional Fourier coefficient obtained by restricting the
plane kernel to a coordinate line. -/
theorem line_sum {C : ℝ} (hc : 0 ≤ C) (c : Fin L → Fin L → ℝ)
    (bound : ∀ i j, c i j ≤ C / (1+(freq i : ℝ)^2+(freq j : ℝ)^2))
    (i : Fin L) : ∑ j, c i j ≤ 12*C/(1+(freq i : ℝ)) := by
  let x := (freq i : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  let f := fun j : ℕ => 1 / (1+x^2+(j:ℝ)^2)
  let g := fun j : ℕ => 1 / (1+x+(j:ℝ))
  have step (j : ℕ) : f j ≤ 6 * (g j - g (j+1)) := by
    unfold f g
    rw [Nat.cast_add, Nat.cast_one]
    exact line_point hx (by positivity)
  calc
    _ ≤ ∑ j, C * f (freq j) := by
      apply sum_le_sum
      intro j _
      rw [show C * f (freq j) = C / (1+x^2+(freq j:ℝ)^2) by unfold f; ring]
      exact bound i j
    _ = C * ∑ j : Fin L, f (freq j) := (mul_sum _ _ _).symm
    _ ≤ C * (2 * ∑ j ∈ range (L+1), 6 * (g j - g (j+1))) := by
      apply mul_le_mul_of_nonneg_left _ hc
      refine (freq_sum f (fun _ => by unfold f; positivity) L).trans ?_
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => step j) (by norm_num)
    _ ≤ C * (2 * (6 * g 0)) := by
      rw [← mul_sum, sum_range_sub']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold g; positivity)) (by norm_num))
        (by norm_num)) hc
    _ = _ := by simp only [g, x, Nat.cast_zero, add_zero]; ring

/-- A single telescoping comparison controls low and high frequencies. -/
private theorem step_bound {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    (1/(1+x))^2 * min 1 ((1+x)^2*r^2) ≤
      4*r * (1/(1+r*x) - 1/(1+r*(x+1))) := by
  let u := min 1 ((1+x)^2*r^2)
  have hu : 0 ≤ u := le_min zero_le_one (by positivity)
  have h₁ : u ≤ 1 := min_le_left _ _
  have h₂ : u ≤ (1+x)^2*r^2 := min_le_right _ _
  have hd : (1+r*x)*(1+r*(x+1)) ≤ 2+2*((1+x)^2*r^2) := by
    nlinarith only [sq_nonneg (1-r*(1+x)), mul_nonneg hr
      (show 0 ≤ 1+r*(x+1) by positivity)]
  have h : u * ((1+r*x)*(1+r*(x+1))) ≤ 4*r^2 * (1+x)^2 := by
    refine (mul_le_mul_of_nonneg_left hd hu).trans ?_
    linarith only [h₂, mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ (1+x)^2*r^2 by positivity)]
  rw [show 4*r * (1/(1+r*x) - 1/(1+r*(x+1))) =
      4*r^2 / ((1+r*x)*(1+r*(x+1))) by field_simp; ring]
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr h

private theorem weighted_sum {r : ℝ} (hr : 0 ≤ r) (L : ℕ) :
    ∑ i : Fin L, (1/(1+(freq i:ℝ)))^2 * min 1 ((1+(freq i:ℝ))^2*r^2) ≤
      8*r := by
  let f := fun j : ℕ => (1/(1+(j:ℝ)))^2 * min 1 ((1+(j:ℝ))^2*r^2)
  let g := fun j : ℕ => 1/(1+r*(j:ℝ))
  have step (j : ℕ) : f j ≤ 4*r * (g j - g (j+1)) := by
    unfold f g
    rw [Nat.cast_add, Nat.cast_one]
    exact step_bound (by positivity) hr
  refine (freq_sum f (fun j => mul_nonneg (sq_nonneg _)
    (le_min zero_le_one (by positivity))) L).trans ?_
  calc
    _ ≤ 2 * ∑ j ∈ range (L+1), 4*r * (g j - g (j+1)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => step j) (by norm_num)
    _ ≤ 2 * (4*r * g 0) := by
      rw [← mul_sum, sum_range_sub']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_self _ (by unfold g; positivity)) (by positivity)) (by norm_num)
    _ = _ := by simp [g]; ring

private theorem line_contribution (c : Fin L → ℝ) {C : ℝ}
    (pos : ∀ i, 0 ≤ c i) (bound : ∀ i, c i ≤ C / (1+(freq i:ℝ)))
    {r : ℝ} (hr : 0 ≤ r) (w : Fin L → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, w i ≤ min 1 ((1+(freq i:ℝ))^2*r^2)) :
    ∑ i, (c i)^2 * w i ≤ 8*C^2*r := by
  calc
    _ ≤ ∑ i : Fin L, C^2 * ((1/(1+(freq i:ℝ)))^2 *
        min 1 ((1+(freq i:ℝ))^2*r^2)) := by
      apply sum_le_sum
      intro i _
      have h := mul_le_mul (pow_le_pow_left₀ (pos i) (bound i) 2)
        (hle i) (hw i) (sq_nonneg _)
      exact h.trans_eq (by ring)
    _ ≤ C^2 * (8*r) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_sum hr L) (sq_nonneg _)
    _ = _ := by ring

theorem line_sq (c : Fin L → ℝ) {C : ℝ}
    (pos : ∀ i, 0 ≤ c i) (bound : ∀ i, c i ≤ C / (1+(freq i:ℝ))) :
    ∑ i, (c i)^2 ≤ 8*C^2 := by
  have h (i : Fin L) : (1:ℝ) ≤ min 1 ((1+(freq i:ℝ))^2*1^2) := by
    apply le_min le_rfl
    nlinarith [show (0:ℝ) ≤ freq i by positivity]
  simpa only [mul_one] using line_contribution c pos bound
    (r := 1) zero_le_one (fun _ => 1) (fun _ => zero_le_one) h

theorem line_shift (c : Fin L → ℝ) {C : ℝ}
    (pos : ∀ i, 0 ≤ c i) (bound : ∀ i, c i ≤ C / (1+(freq i:ℝ)))
    {r : ℝ} (hr : 0 ≤ r) :
    ∑ i, (c i)^2 * min 1 ((freq i:ℝ)^2 * r^2) ≤ 8*C^2*r := by
  refine line_contribution c pos bound hr _ (fun _ =>
    le_min zero_le_one (by positivity)) ?_
  intro i
  apply min_le_min le_rfl
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_left zero_le_one) _) (sq_nonneg _)

private theorem separate {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    C / (1+x^2+y^2) ≤ (3*|C|/(1+x))/(1+y) := by
  rw [div_div]
  refine (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : (1+x)*(1+y) ≤ 3*(1+x^2+y^2) := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (x-1), sq_nonneg (y-1)]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg C)]

private theorem plane_row (c : Fin L → Fin L → ℝ) {C : ℝ}
    (pos : ∀ i j, 0 ≤ c i j)
    (bound : ∀ i j, c i j ≤ C / (1+(freq i : ℝ)^2+(freq j : ℝ)^2))
    (i : Fin L) : ∑ j, (c i j)^2 ≤ 8*(3*|C|/(1+(freq i:ℝ)))^2 := by
  exact line_sq (c i) (pos i) (fun j => (bound i j).trans
    (separate (by positivity) (by positivity)))

theorem plane_sq (c : Fin L → Fin L → ℝ) {C : ℝ}
    (pos : ∀ i j, 0 ≤ c i j)
    (bound : ∀ i j, c i j ≤ C / (1+(freq i : ℝ)^2+(freq j : ℝ)^2)) :
    ∑ i, ∑ j, (c i j)^2 ≤ 576*C^2 := by
  refine (sum_le_sum (fun i _ => plane_row c pos bound i)).trans ?_
  rw [← mul_sum]
  have h := line_sq (fun i : Fin L => 3*|C|/(1+(freq i:ℝ))) (C := 3*|C|)
    (fun i => by positivity) (fun _ => le_rfl)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  rw [mul_pow, sq_abs]
  ring

private theorem plane_one_shift (c : Fin L → Fin L → ℝ) {C : ℝ}
    (pos : ∀ i j, 0 ≤ c i j)
    (bound : ∀ i j, c i j ≤ C / (1+(freq i : ℝ)^2+(freq j : ℝ)^2))
    {r : ℝ} (hr : 0 ≤ r) :
    ∑ i, ∑ j, (c i j)^2 * min 1 ((freq i:ℝ)^2*r^2) ≤ 576*C^2*r := by
  calc
    _ ≤ ∑ i : Fin L, 8 * ((3*|C|/(1+(freq i:ℝ)))^2 *
        min 1 ((freq i:ℝ)^2*r^2)) := by
      apply sum_le_sum
      intro i _
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (plane_row c pos bound i)
        (le_min zero_le_one (by positivity))
    _ ≤ 8 * (8 * (3 * |C|)^2 * r) := by
      rw [← mul_sum]
      have h := line_shift (fun i : Fin L => 3*|C|/(1+(freq i:ℝ))) (C := 3*|C|)
        (fun i => by positivity) (fun _ => le_rfl) hr
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_pow, sq_abs]; ring

theorem plane_shift (c : Fin L → Fin L → ℝ) {C : ℝ}
    (pos : ∀ i j, 0 ≤ c i j)
    (bound : ∀ i j, c i j ≤ C / (1+(freq i : ℝ)^2+(freq j : ℝ)^2))
    {r : ℝ} (hr : 0 ≤ r) :
    ∑ i, ∑ j, (c i j)^2 *
      (min 1 ((freq i:ℝ)^2*r^2) + min 1 ((freq j:ℝ)^2*r^2)) ≤ 1152*C^2*r := by
  have hx := plane_one_shift c pos bound hr
  have hy := plane_one_shift (fun i j => c j i) (C := C) (fun i j => pos j i)
    (fun i j => by rw [add_right_comm]; exact bound j i) hr
  rw [sum_comm] at hy
  simp only [mul_add, sum_add_distrib]
  linarith only [hx, hy]

#print axioms freq_sum
#print axioms line_sum
#print axioms line_sq
#print axioms line_shift
#print axioms plane_sq
#print axioms plane_shift

end Meeting.Four
