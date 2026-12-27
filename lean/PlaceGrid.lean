import SectionFour

/-!
# Tests of the folded first meeting

The one-Lipschitz condition is imposed only on the unit square. We use
the sum of coordinate distances, so the class includes all tests with
Euclidean Lipschitz constant at most one. Subtracting the torus mean
controls the amplitude, even when the original test has an arbitrary
additive constant.
-/

noncomputable section
namespace Meeting.Place
open Finset hiding fold
open ReflectedWalks.Images ReflectedWalks.UniformHits Meeting.Four
open Meeting.Torus hiding freq
variable {n : ℕ} {f : ℝ → ℝ → ℝ}

def Lip (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
    |f x y - f u v| ≤ |x-u| + |y-v|

def coord (i : Fin (2*n)) : ℝ := (freq i : ℝ) / n

def eval (f : ℝ → ℝ → ℝ) (a : Point n) : ℝ :=
  f ((project a).1 / (n:ℝ)) ((project a).2 / (n:ℝ))

theorem eval_coord (a : Point n) : eval f a = f (coord a.1) (coord a.2) := rfl

def grid (n : ℕ) (f : ℝ → ℝ → ℝ) := unitMass n * ∑ a : Point n, eval f a

def centeredTest (f : ℝ → ℝ → ℝ) (a : Point n) := eval f a - grid n f

theorem coord_mem (i : Fin (2*n)) : coord i ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < n := by have := i.isLt; omega
  unfold coord
  exact ⟨by positivity, (div_le_one (by positivity)).mpr
    (by exact_mod_cast (show freq i ≤ n by unfold freq; omega))⟩

theorem eval_range (hf : Lip f) (a b : Point n) : |eval f a - eval f b| ≤ 2 := by
  have unit (i j : Fin (2*n)) : |coord i - coord j| ≤ 1 := by
    obtain ⟨hi,hi'⟩ := coord_mem i
    obtain ⟨hj,hj'⟩ := coord_mem j
    rw [abs_le]
    constructor <;> linarith
  refine (hf _ (coord_mem a.1) _ (coord_mem a.2) _ (coord_mem b.1) _ (coord_mem b.2)).trans ?_
  linarith only [unit a.1 b.1, unit a.2 b.2]

theorem grid_card (n : ℕ) : Fintype.card (Point n) = sites n := by
  simp only [Point, Fintype.card_prod, Fintype.card_fin, sites, sq]

theorem unif_le (hn : 0 < n) {g : Point n → ℝ} {B : ℝ} (hg : ∀ a, g a ≤ B) :
    unitMass n * ∑ a, g a ≤ B := by
  calc
    _ ≤ unitMass n * ∑ _a : Point n, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hg a) (by unfold unitMass; positivity)
    _ = B := by
      rw [sum_const, card_univ, grid_card, nsmul_eq_mul, ← mul_assoc, mul_comm (unitMass n),
        scaling hn, one_mul]

theorem centeredTest_sum (hn : 0 < n) (f : ℝ → ℝ → ℝ) :
    ∑ a : Point n, centeredTest f a = 0 := by
  unfold centeredTest grid
  rw [sum_sub_distrib, sum_const, card_univ, grid_card, nsmul_eq_mul, ← mul_assoc,
    scaling hn, one_mul, sub_self]

theorem centeredTest_abs (hf : Lip f) (a : Point n) : |centeredTest f a| ≤ 2 := by
  have hn : 0 < n := by have := a.1.isLt; omega
  let w := fun _ : Point n => unitMass n
  have hw : ∑ b, w b = 1 := by
    rw [sum_const, card_univ, grid_card, nsmul_eq_mul, scaling hn]
  have e := avg_error (f := fun _ => eval f a) (g := eval f)
    (fun _ => show 0 ≤ unitMass n by unfold unitMass; positivity) hw
    (fun b _ => eval_range hf a b)
  rw [avg_const _ hw, avg, ← mul_sum] at e
  exact e

/-- Folding is nonexpansive across the seam and both reflection points. -/
theorem coord_shift (i j : Fin (2*n)) : |coord (j+i) - coord i| ≤ coord j := by
  have h (a b : Fin (2*n)) : |(freq b:ℝ) - freq a| ≤ (freq (b-a):ℝ) := by
    rw [freq_sub, abs_sub_le_iff]
    constructor <;> rw [sub_le_iff_le_add] <;>
      norm_cast <;> unfold freq ReflectedWalks.Images.dist fold <;> omega
  letI : NeZero (2*n) := ⟨by have := i.isLt; omega⟩
  have e := h i (j+i)
  rw [add_sub_cancel_right] at e
  unfold coord
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact div_le_div_of_nonneg_right e (by positivity)

private theorem coord_scale (z : Point n) (i : Fin (2*n))
    (hi : (freq i:ℝ)^2 ≤ dispSq z) : coord i ≤ 2 * dispScale z := by
  have hn : 0 < n := by have := i.isLt; omega
  let r := (freq i:ℝ) / ((2*n:ℕ):ℝ)
  have hr : r ≤ (dispScale z)^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    unfold r
    rw [div_pow, ← pow_mul, dispScale_fourth, sites, Nat.cast_pow]
    exact div_le_div_of_nonneg_right hi (sq_nonneg _)
  have h1 : r ≤ 1 := (div_le_one (by positivity)).mpr
    (by exact_mod_cast (show freq i ≤ 2*n by unfold freq; omega))
  have h2 : r ≤ dispScale z := by
    apply le_of_sq_le_sq _ (show 0 ≤ dispScale z from Real.sqrt_nonneg _)
    have h0 : 0 ≤ r := by unfold r; positivity
    nlinarith only [hr, mul_le_mul_of_nonneg_left h1 h0]
  have e : coord i = 2 * r := by
    unfold coord r
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

theorem eval_shift (hf : Lip f) (a z : Point n) :
    |eval f (translate a z) - eval f a| ≤ 4 * dispScale z := by
  rw [translate_add_fin]
  refine (hf _ (coord_mem (z.1+a.1)) _ (coord_mem (z.2+a.2))
      _ (coord_mem a.1) _ (coord_mem a.2)).trans ?_
  refine (add_le_add (coord_shift a.1 z.1) (coord_shift a.2 z.2)).trans ?_
  linarith only [coord_scale z z.1 (le_add_of_nonneg_right (sq_nonneg _)),
    coord_scale z z.2 (le_add_of_nonneg_left (sq_nonneg _))]

#print axioms eval_range
#print axioms centeredTest_sum
#print axioms centeredTest_abs
#print axioms coord_shift
#print axioms eval_shift
end Meeting.Place
