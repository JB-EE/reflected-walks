import RampArea

/-! Continuous majorants and minorants for closed rectangles. -/
noncomputable section
namespace Meeting.Box
open Meeting.Place Filter Topology

def rect (a b x y : ℝ) : ℝ := if x ≤ a ∧ y ≤ b then 1 else 0
def test (d a b x y : ℝ) : ℝ := ramp d a x * ramp d b y

variable {d : ℝ}

private theorem ramp_bound (hd : 0 < d) (a x : ℝ) :
    0 ≤ ramp d a x ∧ ramp d a x ≤ d :=
  ⟨le_min hd.le (le_max_left _ _), min_le_left _ _⟩

private theorem ramp_lip (d a x u : ℝ) : |ramp d a x - ramp d a u| ≤ |x-u| := by
  have h := le_abs_self (x-u)
  have h' := neg_le_abs (x-u)
  rw [abs_sub_le_iff]
  simp only [ramp, min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem test_ok (hd : 0 < d) (hd' : d ≤ 1) (a b : ℝ) :
    Lip (test d a b) ∧ Bounded (test d a b) := by
  have bound (c z : ℝ) : |ramp d c z| ≤ 1 := by
    obtain ⟨h,h'⟩ := ramp_bound hd c z
    rw [abs_of_nonneg h]
    exact h'.trans hd'
  constructor
  · intro x _ y _ u _ v _
    refine (abs_sub_le _ (test d a b u y) _).trans ?_
    unfold test
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    exact add_le_add
      ((mul_le_mul (ramp_lip d a x u) (bound b y) (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _))
      ((mul_le_mul (bound a u) (ramp_lip d b y v) (abs_nonneg _) one_pos.le).trans_eq (one_mul _))
  · intro x _ y _
    rw [test, abs_mul]
    exact (mul_le_mul (bound a x) (bound b y) (abs_nonneg _) one_pos.le).trans_eq (one_mul _)

theorem brackets (hd : 0 < d) (a b x y : ℝ) :
    test d a b x y ≤ d^2 * rect a b x y ∧
    d^2 * rect a b x y ≤ test d (a+d) (b+d) x y := by
  obtain ⟨_,h⟩ := ramp_bound hd a x
  obtain ⟨h',hh⟩ := ramp_bound hd b y
  unfold rect test
  split
  · next e =>
    have hx : ramp d (a+d) x = d := min_eq_left (le_max_of_le_right (by linarith [e.1]))
    have hy : ramp d (b+d) y = d := min_eq_left (le_max_of_le_right (by linarith [e.2]))
    rw [mul_one, sq, hx, hy]
    exact ⟨mul_le_mul h hh h' hd.le,le_rfl⟩
  · next e =>
    rw [mul_zero]
    refine ⟨?_,mul_nonneg (ramp_bound hd _ _).1 (ramp_bound hd _ _).1⟩
    by_cases ha : x ≤ a
    · have hy : b < y := lt_of_not_ge fun hby => e ⟨ha,hby⟩
      simp [ramp, max_eq_left (sub_nonpos.mpr hy.le), min_eq_right hd.le]
    · simp [ramp, max_eq_left (sub_nonpos.mpr (lt_of_not_ge ha).le), min_eq_right hd.le]

theorem test_area (d a b : ℝ) : integral (test d a b) =
    (∫ x in (0:ℝ)..1, ramp d a x) * (∫ y in (0:ℝ)..1, ramp d b y) := by
  unfold integral test
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

#print axioms test_ok
#print axioms brackets
#print axioms test_area
end Meeting.Box
