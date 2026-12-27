import OriginDef

/-!
# Comparing the regular Fourier remainder on a cell and its subcells

For both the sine symbol and its linear approximation, use coordinates
in units of the coarse grid. A subcell changes each coordinate by at
most one. Outside the small box both denominators are bounded below
by n²/k², so inverting them costs at most k⁴/n⁴.
-/

noncomputable section
namespace Meeting.Three
open Finset Real
variable {n m k : ℕ}

private theorem sine_diff (x y : ℝ) : |sin x - sin y| ≤ |x-y| := by
  rw [sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * |(x-y)/2| * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
      abs_sin_le_abs (by norm_num)) (abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_one]
      ring

/-- True selects the discrete symbol and false the linear comparison. -/
private def cellAxis (q : Bool) (n : ℕ) (x : ℝ) :=
  if q then side n * sin (π * |x| / side n) else π*x

private theorem axis_dilate (hm : 0 < m) (hn : 0 < n) (q : Bool) (x : ℝ) :
    cellAxis q n (x / m) = cellAxis q (m*n) x / m := by
  have hs := side_pos hn
  have hm' : (0:ℝ) < m := by positivity
  have e : side (m*n) = m * side n := by
    unfold side
    rw [Nat.cast_mul]
    ring
  cases q with
  | false => simp only [cellAxis, Bool.false_eq_true, ↓reduceIte, mul_div_assoc]
  | true =>
    simp only [cellAxis, ↓reduceIte, e, abs_div, abs_of_pos hm']
    rw [show π * (|x| / m) / side n = π * |x| / (m * side n) by field_simp,
      mul_assoc, mul_div_cancel_left₀ _ hm'.ne']

private theorem axis_lower (hn : 0 < n) (q : Bool) (x : ℤ) (hx : |x| ≤ (n:ℤ)) :
    4*(x:ℝ)^2 ≤ (cellAxis q n x)^2 := by
  cases q with
  | true => exact part_lower hn x hx
  | false =>
    change _ ≤ (π*(x:ℝ))^2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [two_le_pi]) (sq_nonneg _)

private theorem axis_upper (q : Bool) (x : ℝ) (hx : |x| ≤ n) :
    |cellAxis q n x| ≤ 4*(n:ℝ) := by
  cases q with
  | false =>
    change |π*x| ≤ _
    rw [abs_mul, abs_of_pos pi_pos]
    exact mul_le_mul pi_le_four hx (abs_nonneg _) (by norm_num)
  | true =>
    change |side n * sin _| ≤ _
    rw [abs_mul, abs_of_nonneg (by unfold side; positivity : 0 ≤ side n)]
    refine (mul_le_of_le_one_right (by unfold side; positivity) (abs_sin_le_one _)).trans ?_
    unfold side
    linarith only [Nat.cast_nonneg (α := ℝ) n]

private theorem axis_change (hn : 0 < n) (q : Bool) (x y : ℝ) (h : |x-y| ≤ 1) :
    |cellAxis q n x - cellAxis q n y| ≤ 4 := by
  have hs := side_pos hn
  cases q with
  | false =>
    change |π*x - π*y| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos pi_pos]
    exact (mul_le_of_le_one_right pi_pos.le h).trans pi_le_four
  | true =>
    change |side n * sin _ - side n * sin _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left (sine_diff _ _) hs.le).trans ?_
    rw [← sub_div, ← mul_sub, abs_div, abs_of_pos hs, mul_div_cancel₀ _ hs.ne',
      abs_mul, abs_of_pos pi_pos]
    exact (mul_le_of_le_one_right pi_pos.le ((abs_abs_sub_abs_le x y).trans h)).trans pi_le_four

private theorem axis_square_change (hn : 0 < n) (q : Bool) (x y : ℝ)
    (hx : |x| ≤ n) (hy : |y| ≤ n) (h : |x-y| ≤ 1) :
    |(cellAxis q n x)^2 - (cellAxis q n y)^2| ≤ 32*(n:ℝ) := by
  rw [sq_sub_sq, abs_mul]
  have hs := (abs_add_le _ _).trans (add_le_add (axis_upper q x hx) (axis_upper q y hy))
  exact (mul_le_mul hs (axis_change hn q x y h) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

private theorem scaled_lower {x X : ℝ} (h : (n:ℝ) ≤ 2*|x| * k)
    (hl : 4*x^2 ≤ X) : (n:ℝ)^2 ≤ X*(k:ℝ)^2 := by
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) h 2
  rw [mul_pow, mul_pow, sq_abs] at hs
  norm_num at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))

private theorem axis_cell (hm : 0 < m) (hk : 0 < k) (hn : 2*k ≤ n)
    (q : Bool) {i : ℤ} (hi : i ∈ rect n) {u : ℕ} (hu : u ∈ range m) :
    let j := (m:ℤ)*i + (u:ℤ)
    let X := (cellAxis q n i)^2
    let Y := (cellAxis q (m*n) j)^2 / (m:ℝ)^2
    |X-Y| ≤ 32*(n:ℝ) ∧
      (((n/k:ℕ):ℤ) < |i| → (n:ℝ)^2 ≤ X*(k:ℝ)^2 ∧ (n:ℝ)^2 ≤ Y*(k:ℝ)^2) := by
  have hn0 : 0 < n := by omega
  have hm0 : (0:ℝ) < m := by positivity
  have hmz : (0:ℤ) ≤ m := by positivity
  rw [rect, mem_Icc] at hi
  rw [mem_range] at hu
  let j := (m:ℤ)*i + (u:ℤ)
  have hi' : |i| ≤ (n:ℤ) := by rw [abs_le]; omega
  have hj : |j| ≤ ((m*n:ℕ):ℤ) := by
    have hl := mul_le_mul_of_nonneg_left hi.1 hmz
    have hr := mul_le_mul_of_nonneg_left hi.2 hmz
    rw [mul_neg] at hl
    rw [mul_sub, mul_one] at hr
    rw [Nat.cast_mul, abs_le]
    unfold j
    omega
  have hx : |(i:ℝ)| ≤ n := by exact_mod_cast hi'
  have hy : |(j:ℝ) / m| ≤ n := by
    rw [abs_div, abs_of_pos hm0, div_le_iff₀ hm0, mul_comm]
    exact_mod_cast hj
  have hxy : |(i:ℝ) - (j:ℝ)/m| ≤ 1 := by
    have he : (i:ℝ) - (j:ℝ)/m = -((u:ℝ)/m) := by
      unfold j
      push_cast
      field_simp
      ring
    rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)/m)]
    exact (div_le_one hm0).mpr (by exact_mod_cast hu.le)
  change |(cellAxis q n i)^2 - (cellAxis q (m*n) j)^2 / (m:ℝ)^2| ≤ _ ∧ _
  constructor
  · rw [← div_pow, ← axis_dilate hm hn0 q]
    exact axis_square_change hn0 q _ _ hx hy hxy
  intro hfar
  have hf : n/k < i.natAbs := by
    have : ((n/k:ℕ):ℤ) < (i.natAbs:ℤ) := by rwa [Int.natCast_natAbs]
    exact_mod_cast this
  have hf' : (n:ℝ) < |(i:ℝ)| * k := by
    have h := (Nat.div_lt_iff_lt_mul hk).mp hf
    have h' : (n:ℝ) < (i.natAbs:ℝ) * k := by exact_mod_cast h
    rwa [Int.cast_natAbs, Int.cast_abs] at h'
  have hb : 2*(k:ℝ) ≤ n := by exact_mod_cast hn
  have hd : |(i:ℝ)| - |(j:ℝ)/m| ≤ 1 :=
    (le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans hxy)
  have hnorm : (n:ℝ) ≤ 2*|(j:ℝ)/m| * k := by
    linarith only [hb, hf', mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) k)]
  refine ⟨scaled_lower (by linarith only [hf', Nat.cast_nonneg (α := ℝ) n] :
    (n:ℝ) ≤ 2*|(i:ℝ)| * k) (axis_lower hn0 q i hi'), scaled_lower hnorm ?_⟩
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (axis_lower (Nat.mul_pos hm hn0) q j hj) (sq_nonneg _)

private theorem reciprocal_change {X Y : ℝ} (hn : 0 < n)
    (hx : (n:ℝ)^2 ≤ X*(k:ℝ)^2) (hy : (n:ℝ)^2 ≤ Y*(k:ℝ)^2)
    (h : |X-Y| ≤ 64*(n:ℝ)) :
    |1/X - 1/Y| ≤ 64 * (k:ℝ)^4 / (n:ℝ)^3 := by
  have x : 0 < X := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hx) (sq_nonneg _)
  have y : 0 < Y := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hy) (sq_nonneg _)
  have hprod := mul_le_mul hx hy (sq_nonneg _) (by positivity)
  rw [show 1/X - 1/Y = (Y-X)/(X*Y) by field_simp, abs_div,
    abs_of_pos (mul_pos x y), abs_sub_comm Y X, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)^3)).trans ?_
  linarith only [hprod]

private def cellTerm (q : Bool) (n : ℕ) (p : ℤ × ℤ) :=
  1 / ((cellAxis q n p.1)^2 + (cellAxis q n p.2)^2)

private theorem cellTerm_far (hm : 0 < m) (hk : 0 < k) (hn : 2*k ≤ n)
    (q : Bool) {p : ℤ × ℤ} (hp : p ∈ rect n ×ˢ rect n) (hfar : p ∉ box (n/k))
    {u : ℕ × ℕ} (hu : u ∈ range m ×ˢ range m) :
    |cellTerm q n p - (m:ℝ)^2 * cellTerm q (m*n) (subCell m p u)| ≤
      64 * (k:ℝ)^4 / (n:ℝ)^3 := by
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨ei,fi⟩ := axis_cell hm hk hn q hi ha
  obtain ⟨ej,fj⟩ := axis_cell hm hk hn q hj hb
  have hf : ((n/k:ℕ):ℤ) < |p.1| ∨ ((n/k:ℕ):ℤ) < |p.2| := by
    by_contra! he
    exact hfar (mem_product.mpr
      ⟨mem_Icc.mpr (abs_le.mp he.1), mem_Icc.mpr (abs_le.mp he.2)⟩)
  unfold cellTerm
  rw [mul_one_div, ← one_div_div _ ((m:ℝ)^2), add_div]
  apply reciprocal_change (by omega : 0 < n)
  · rw [add_mul]
    rcases hf with hi'|hj'
    · exact (fi hi').1.trans (le_add_of_nonneg_right (by positivity))
    · exact (fj hj').1.trans (le_add_of_nonneg_left (by positivity))
  · rw [add_mul]
    rcases hf with hi'|hj'
    · exact (fi hi').2.trans (le_add_of_nonneg_right (by positivity))
    · exact (fj hj').2.trans (le_add_of_nonneg_left (by positivity))
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add ei ej).trans_eq (by ring))

private theorem errCell_eq (n : ℕ) (p : ℤ × ℤ) :
    errCell n p = cellTerm true n p - cellTerm false n p := by
  have he : cellTerm false n p = w p / π^2 := by
    simp only [cellTerm, cellAxis, Bool.false_eq_true, ↓reduceIte, mul_pow,
      w, div_div, mul_comm (π^2), add_mul]
  rw [he]
  rfl

/-- The difference in regular remainders on any far cell, uniformly over
all rectangular refinement factors and all choices of the subcell. -/
theorem cell_far {n m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : 2*k ≤ n)
    {p : ℤ × ℤ} (hp : p ∈ rect n ×ˢ rect n) (hfar : p ∉ box (n/k))
    {u : ℕ × ℕ} (hu : u ∈ range m ×ˢ range m) :
    |errCell n p - (m:ℝ)^2 * errCell (m*n) (subCell m p u)| ≤
      1000 * (k:ℝ)^4 / (n:ℝ)^3 := by
  rw [errCell_eq, errCell_eq, mul_sub, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (cellTerm_far hm hk hn true hp hfar hu)
    (cellTerm_far hm hk hn false hp hfar hu)).trans ?_)
  rw [← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (by positivity)) (by positivity)

#print axioms cell_far
end Meeting.Three
