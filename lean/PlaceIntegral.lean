import PlaceLine

/-!
# The product trapezoidal rule on the unit square

The integral is the iterated Lebesgue integral with respect to ordinary
length on both axes. The two one-dimensional errors add to at most 1/n.
-/

noncomputable section
namespace Meeting.Place
open Finset ReflectedWalks.Images Meeting.Torus
variable {n : ℕ} {f : ℝ → ℝ → ℝ}

def integral (f : ℝ → ℝ → ℝ) :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y

theorem Lip.slice (hf : Lip f) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : LineLip (f x) := by
  intro y hy v hv
  simpa only [sub_self, abs_zero, zero_add] using hf x hx y hy x hx v hv

theorem Lip.marginal (hf : Lip f) :
    LineLip (fun x => ∫ y in (0:ℝ)..1, f x y) := by
  intro x hx u hu
  have err : ∀ y ∈ Set.uIoc (0:ℝ) 1, ‖f x y - f u y‖ ≤ |x-u| := by
    rw [Set.uIoc_of_le zero_le_one]
    intro y hy
    have h := Set.Ioc_subset_Icc_self hy
    simpa only [Real.norm_eq_abs, sub_self, abs_zero, add_zero] using hf x hx y h u hu y h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y => f x y - f u y) err
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub
    ((hf.slice hx).integrable le_rfl le_rfl zero_le_one)
    ((hf.slice hu).integrable le_rfl le_rfl zero_le_one), sub_zero, abs_one, mul_one] at h
  exact h

theorem grid_eq (n : ℕ) (f : ℝ → ℝ → ℝ) :
    grid n f = line n (fun x => line n (f x)) := by
  unfold grid line
  rw [Fintype.sum_prod_type, ← mul_sum, ← mul_assoc, ← sq, div_pow, one_pow]
  rw [unitMass, sites, Nat.cast_pow]
  rfl

private theorem line_compare (hn : 0 < n) (hf : Lip f) :
    |line n (fun x => line n (f x)) -
      line n (fun x => ∫ y in (0:ℝ)..1, f x y)| ≤ 1 / (n:ℝ) / 2 := by
  let w := fun _ : Fin (2*n) => 1 / ((2*n:ℕ):ℝ)
  have hw : ∑ i, w i = 1 := by
    unfold w
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_self (by positivity)]
  have e := avg_error (w := w) (f := fun i => line n (f (coord i)))
    (g := fun i => ∫ y in (0:ℝ)..1, f (coord i) y)
    (fun i => by unfold w; positivity) hw
    (fun i _ => line_error hn (hf.slice (coord_mem i)))
  simpa only [avg, w, ← mul_sum, line] using e

theorem grid_error (hn : 0 < n) (hf : Lip f) :
    |grid n f - integral f| ≤ 1 / (n:ℝ) := by
  rw [grid_eq]
  refine (abs_sub_le _ (line n (fun x => ∫ y in (0:ℝ)..1, f x y)) _).trans ?_
  exact (add_le_add (line_compare hn hf) (line_error hn hf.marginal)).trans_eq (by ring)

#print axioms Lip.slice
#print axioms Lip.marginal
#print axioms grid_eq
#print axioms grid_error
end Meeting.Place
