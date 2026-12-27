import Trace4
import Model4
import TransitionGreen
import Restart4

/-! No separate assumptions on Fourier coefficients, transition bounds or
moments are required in the restarted window. All signs are retained. -/
noncomputable section
namespace Meeting.Four
open Finset ReflectedWalks.Images ReflectedWalks.UniformHits Meeting.Torus
variable {n : ℕ} [NeZero (2*n)]

def probability (n : ℕ) [NeZero (2*n)] (t i j : ℕ) := single t 0 (pack n i j)

theorem signed_probability (t : ℕ) (a b : Point n) (s : Sign) :
    signedValue (probability n t) s a b = single t b (reflect s a) := by
  rw [signed_sub, probability, pack_low]
  exact (folded_single t b (reflect s a)).symm

theorem signed_green (a b : Point n) (s : Sign) :
    signedValue (green n) s a b = K (b-reflect s a) - 1/(2*(sites n:ℝ)) := by
  rw [signed_sub, green_grid]

theorem green_series (a b : Point n) (ha : parity a = parity b) (s : Sign) :
    HasSum (fun t => single (2*t) b (reflect s a) - 1/((sites n:ℝ)/2))
      (signedValue (green n) s a b) := by
  rw [signed_green, K_wave, show 1/((sites n:ℝ)/2) = 2*unitMass n by unfold unitMass; ring]
  exact green_hasSum (by have := NeZero.pos (2*n); omega) b (reflect s a)
    (by rw [parity_reflect, ha])

def observable (a : Point n) := trace (green n) a - unitMass n * ∑ z : Point n, trace (green n) z

theorem centered (hn : 0 < n) : ∑ a : Point n, observable a = 0 := by
  have hc : Fintype.card (Point n) = sites n := by
    simp only [Point, Fintype.card_prod, Fintype.card_fin, sites, sq]
  unfold observable
  rw [sum_sub_distrib, sum_const, card_univ, hc, nsmul_eq_mul, ← mul_assoc, scaling hn,
    one_mul, sub_self]

variable (q : Scenario n)

def window : Window q.law where
  T := sites n
  time := by have := q.size; unfold sites; positivity
  p := fun t z => single t 0 z
  shift := translate
  q := fun t s x z => single t x.val.2 (reflect s (translate (firstSite x) z))
  g := observable
  r := dispScale
  B := 128
  H := Real.sqrt shiftC
  bpos := by norm_num
  hpos := Real.sqrt_nonneg _
  ppos := fun t _ z => single_nonneg t 0 z
  mass := fun t _ => single_mass t 0
  moment := fun t _ => displacement_moment t
  kernel := fun t ht _ _ _ => single_sup (by have := q.size; omega) t (by omega) _ _
  modulus := by
    intro z
    simp only [observable, sub_sub_sub_cancel_right]
    exact trace_L1 (by have := q.size; omega) z

theorem representation : q.Representation (window q) where
  time := rfl
  shift := rfl
  factor := by
    intro t _ x s z
    rw [kernel_product]
    have he : single t (firstSite x) (translate (firstSite x) z) = single t 0 z := by
      rw [single_sub, translate_add_fin, add_sub_cancel_right]
    change single t (firstSite x) (translate (firstSite x) z) * _ = _
    rw [he]
    rfl
  center := centered (by have := q.size; omega)

theorem twoStep : (window q).TwoStep (fun x => x.val.2) (green n) (probability n)
    ((sites n:ℝ)/2) (32*unitMass n) (ratio n) := by
  have hn : 0 < n := by have := q.size; omega
  refine ⟨?_, (ratio_pos n).le, ratio_lt hn, ?_, ?_, ?_⟩
  · change (sites n:ℝ) / ((sites n:ℝ)/2) = 2
    have ht := sites_pos hn
    field_simp
  · intro x _ s t _
    rw [signed_probability]
    exact restart t (firstSite x) x.val.2 s
  · intro x _ s
    simp only [signed_probability]
    exact (green_series (firstSite x) x.val.2 (parity_eq x) s).tsum_eq.symm
  · intro x _ s k
    rw [signed_probability]
    exact two_step_mix hn k x.val.2 (reflect s x.val.1) (by rw [parity_reflect, parity_eq])

#print axioms signed_probability
#print axioms signed_green
#print axioms green_series
#print axioms centered
#print axioms window
#print axioms representation
#print axioms twoStep
end Meeting.Four
