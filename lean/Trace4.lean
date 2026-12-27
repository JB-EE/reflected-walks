import RealKernel
import MeanExact
import TraceShift
import Growth4
import Mod4Tilt

/-! Meeting-location estimates on the precise torus used in Section 5.
The kernel is extended to odd displacements only for the norm comparison. -/
noncomputable section
namespace Meeting.Four
open ReflectedWalks.Images ReflectedWalks.UniformHits Meeting.Torus
open Finset hiding fold
open scoped Real
variable {n : ℕ} [NeZero (2*n)]

def pack (n i j : ℕ) [NeZero (2*n)] : Point n :=
  (⟨i % (2*n), Nat.mod_lt _ (NeZero.pos _)⟩, ⟨j % (2*n), Nat.mod_lt _ (NeZero.pos _)⟩)

def green (n : ℕ) [NeZero (2*n)] (i j : ℕ) :=
  K (pack n i j) - 1 / (2 * (sites n:ℝ))

theorem pack_low (x y : Fin (2*n)) :
    pack n (freq x) (freq y) = (low x, low y) := by
  apply Prod.ext <;> apply Fin.ext
  · exact Nat.mod_eq_of_lt (low x).isLt
  · exact Nat.mod_eq_of_lt (low y).isLt

theorem green_grid (x : Point n) :
    green n (freq x.1) (freq x.2) = K x - 1/(2*(sites n:ℝ)) := by
  rw [green, pack_low, K_low]

omit [NeZero (2*n)] in
theorem unsigned_twice (i : Fin (2*n)) : twice n i.val = freq (i+i) := by
  have h := twice_cases i
  have hg := (i+i).isLt
  simp only [twice, ReflectedWalks.Images.fold, freq]
  rcases le_total i.val (2*n-i.val) with hl|hl
  · rw [min_eq_left hl]; rcases h with h|h
    · rw [h]
    · have hb : 2 * i.val ≤ 2*n := by have := i.isLt; omega
      have he : (i+i).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right (show (i+i).val + 2*n ≤ 0 + 2*n by rw [h, Nat.zero_add]; exact hb))
      have he' : 2 * i.val = 2*n := by rw [← h, he, Nat.zero_add]
      rw [he, he', Nat.sub_self, min_eq_right (Nat.zero_le _), min_eq_left (Nat.zero_le _)]
  · rw [min_eq_right hl]; omega

theorem trace_ht (x : Point n) : trace (green n) x = ht x := by
  have z : freq (0 : Fin (2*n)) = 0 := by simp [freq]
  have e (a b : Fin (2*n)) :
      green n (freq a) (freq b) = K (a,b) - 1/(2*(sites n:ℝ)) := green_grid (a,b)
  rw [trace, unsigned_twice, unsigned_twice]
  rw [← z]
  rw [e, e, e, ht, sites, Nat.cast_pow]
  change _ = _ + (_ + K (x.1+x.1, x.2+x.2)) - _
  ring

omit [NeZero (2*n)] in
theorem scale_avg (f : Point n → ℝ) : unitMass n * ∑ x, f x =
    (∑ x, f x) / ((2*n:ℕ):ℝ)^2 := by
  rw [unitMass, sites, Nat.cast_pow, one_div, inv_mul_eq_div]

theorem trace_mean :
    unitMass n * ∑ a : Point n, trace (green n) a =
    2/3 + Real.sqrt 2 / ((2*n:ℕ):ℝ) * ((1+meanQ^(2*n))/(1-meanQ^(2*n))) +
      1/(3*((2*n:ℕ):ℝ)^2) := by
  simp only [trace_ht, scale_avg]
  rw [ht_mean (n := n) rfl, meanB_exact]
  have hs : 0 < Real.sqrt 2 := by positivity
  have hL : (0:ℝ) < ((2*n:ℕ):ℝ) := by exact_mod_cast NeZero.pos (2*n)
  have hd : 0 < 1 - meanQ^(2*n) :=
    sub_pos.mpr (pow_lt_one₀ meanQ_bounds.1.le meanQ_bounds.2 (NeZero.ne _))
  have alg (x y : ℝ) (hx : 0 < x) (hy : 0 < 1-y) :
      2/3 + (1/3 + 2*(x / Real.sqrt 2 * (1+y)/(1-y))) / x^2 =
        2/3 + Real.sqrt 2 / x * ((1+y)/(1-y)) + 1/(3*x^2) := by
    field_simp
    ring_nf
    all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  exact alg _ _ hL hd

theorem trace_second :
    unitMass n * ∑ a : Point n, (trace (green n) a)^2 ≤ 46096 := by
  have hp : (0:ℝ) < ((2*n:ℕ):ℝ) := by exact_mod_cast NeZero.pos (2*n)
  simp only [trace_ht, scale_avg]
  exact (div_le_iff₀ (by positivity)).mpr ht_sq

theorem trace_growth (hn : 1 < n) :
    (1/(2*π^2))*Real.log n ≤ green n 0 0 := by
  have h := green_grid (0 : Point n)
  simp only [Prod.fst_zero, Prod.snd_zero, freq, Fin.val_zero, min_eq_left (Nat.zero_le _),
    sites, Nat.cast_pow] at h
  rw [h]
  exact green_growth hn

theorem W_second (hn : 0 < n) :
    ∑ x : State n, uniform x * (W (green n) x.val.1 x.val.2)^2 ≤ 36928 := by
  refine (W_sq hn (green n) (M := 1154) ?_).trans (by norm_num)
  let L := 2*n
  have h1 : 1 ≤ (sites n:ℝ) := by exact_mod_cast (show 0 < sites n by unfold sites; positivity)
  have h : (1/(2*(sites n:ℝ)))^2 ≤ 1 := by
    have b : 1/(2*(sites n:ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact (pow_le_pow_left₀ (by positivity) b 2).trans (by norm_num)
  have f (a : Point n) :
      (green n (freq a.1) (freq a.2))^2 ≤ 2*(K a)^2 + 2 := by
    rw [green_grid]
    nlinarith only [h, sq_nonneg (K a + 1/(2*(sites n:ℝ)))]
  rw [scale_avg, div_le_iff₀ (by positivity)]
  refine (sum_le_sum (fun a _ => f a)).trans ?_
  have hc : Fintype.card (Point n) = (2*n)^2 := by
    simp only [Point, Fintype.card_prod, Fintype.card_fin, sq]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_pow]
  linarith only [K_sq (L := 2*n)]

theorem trace_L2 (z : Point n) :
    unitMass n * ∑ a : Point n,
      (trace (green n) (translate a z) - trace (green n) a)^2 ≤
      shiftC * (dispScale z)^2 := by
  have hpos : (0:ℝ) < ((2*n:ℕ):ℝ) := by exact_mod_cast NeZero.pos (2*n)
  have comp (x : Fin (2*n)) (h : (freq x:ℝ)^2 ≤ dispSq z) :
      (freq x:ℝ) / ((2*n:ℕ):ℝ) ≤ (dispScale z)^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [div_pow, ← pow_mul, dispScale_fourth, sites, Nat.cast_pow]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  have h := ht_shift z (sq_nonneg (dispScale z))
    (comp z.1 (le_add_of_nonneg_right (sq_nonneg _)))
    (comp z.2 (le_add_of_nonneg_left (sq_nonneg _)))
  simp only [trace_ht, translate_add_fin, add_comm z, scale_avg]
  rw [div_le_iff₀ (by positivity), mul_right_comm]
  exact h

theorem trace_L1 (hn : 0 < n) (z : Point n) :
    unitMass n * ∑ a : Point n, |trace (green n) (translate a z) - trace (green n) a| ≤
      Real.sqrt shiftC * dispScale z := by
  have dc : 0 ≤ dispScale z := Real.sqrt_nonneg _
  have hc : Fintype.card (Point n) = sites n := by
    simp only [Point, Fintype.card_prod, Fintype.card_fin, sites, sq]
  refine modulus_l1 (fun a => trace (green n) (translate a z) - trace (green n) a)
    _ _ (by positivity) (by rw [hc]; exact scaling hn) ?_
  rw [mul_pow, Real.sq_sqrt (by unfold shiftC; exact mul_nonneg (by norm_num) phaseC_nonneg)]
  exact trace_L2 z

#print axioms trace_ht
#print axioms trace_mean
#print axioms trace_second
#print axioms trace_growth
#print axioms W_second
#print axioms trace_L2
#print axioms trace_L1
end Meeting.Four
