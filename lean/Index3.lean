import SectionFour
import Lattice3

/-! The finite Fourier formula at the origin and antipode. Centred
representatives run from −n to n−1, so the Nyquist frequency occurs once.
The omitted alternating mode contributes the same correction in both cases.
-/

noncomputable section
namespace Meeting.Three
open Real Finset ReflectedWalks.Images Meeting.Torus

variable {n : ℕ}

private def centred (k : Fin (2*n)) : ℤ :=
  if k.val < n then (k.val:ℤ) else (k.val:ℤ) - 2*n

private theorem centred_mem (k : Fin (2*n)) : centred k ∈ rect n := by
  rw [rect, mem_Icc, centred]
  split <;> omega

private theorem centred_inj {k j : Fin (2*n)} (h : centred k = centred j) : k = j := by
  apply Fin.ext
  unfold centred at h
  split_ifs at h <;> omega

private theorem centred_surj (i : ℤ) (hi : i ∈ rect n) :
    ∃ k : Fin (2*n), centred k = i := by
  rw [rect, mem_Icc] at hi
  by_cases h : 0 ≤ i
  · refine ⟨⟨i.toNat, by omega⟩, ?_⟩
    simp only [centred]
    split <;> omega
  · refine ⟨⟨(i + 2*n).toNat, by omega⟩, ?_⟩
    simp only [centred]
    split <;> omega

private theorem centred_sum {f : Point n → ℝ} {g : ℤ × ℤ → ℝ}
    (h : ∀ k : Point n, f k = g (centred k.1, centred k.2)) :
    ∑ k, f k = ∑ p ∈ rect n ×ˢ rect n, g p := by
  refine sum_bij (fun k _ => (centred k.1, centred k.2)) ?_ ?_ ?_ ?_
  · exact fun k _ => mem_product.mpr ⟨centred_mem _, centred_mem _⟩
  · intro k _ j _ he
    exact Prod.ext (centred_inj (congrArg Prod.fst he)) (centred_inj (congrArg Prod.snd he))
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨x,hx⟩ := centred_surj i hi
    obtain ⟨y,hy⟩ := centred_surj j hj
    exact ⟨(x,y),mem_univ _, Prod.ext hx hy⟩
  · exact fun k _ => h k

private theorem centred_sin (hn : 0 < n) (k : Fin (2*n)) :
    sin (angle n (centred k)) = sin (π * k.val / side n) := by
  unfold centred angle side
  split
  · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
  · push_cast
    have hk : (k.val:ℝ) < 2*n := by exact_mod_cast k.isLt
    rw [abs_of_neg (sub_neg.mpr hk), show π * -((k.val:ℝ) - 2*n) / (2*n) =
      π - π * k.val / (2*n) by field_simp; ring, sin_pi_sub]

private theorem centred_weight (hn : 0 < n) (x y : Fin (2*n)) :
    weight n (centred x, centred y) = Four.coeff x y := by
  simp only [weight, part, centred_sin hn, Four.coeff, Nat.cast_mul, Nat.cast_ofNat, side]
  ring_nf

variable [NeZero (2*n)]

private theorem centred_axis (hn : 0 < n) (k : Fin (2*n)) :
    axis k (antipode hn).1 0 = signZ (centred k) := by
  simp only [axis, freq, antipode, Fin.val_zero, Nat.cast_zero, sub_zero,
    div_mul_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]
  rw [mul_comm π, ← sub_zero ((k.val:ℝ) * π), cos_nat_mul_pi_sub, cos_zero, mul_one]
  unfold signZ
  split
  · apply Even.neg_one_pow
    rw [Nat.even_iff]
    unfold centred at *
    split_ifs at * <;> omega
  · apply Odd.neg_one_pow
    rw [← Nat.not_even_iff_odd, Nat.even_iff]
    unfold centred at *
    split_ifs at * <;> omega

private theorem kernel_sum (x : Point n) :
    Four.K x = ∑ k : Point n, Four.coeff k.1 k.2 * wave k x 0 := by
  simpa only [sub_zero] using Four.K_wave x 0

/-- The centred integer sum is exactly the finite Fourier series at (n,n)
before the alternating mode is removed. -/
theorem antipode_exact (hn : 0 < n) :
    Four.green n n n = spectralAlt n - 1/(2*side n ^ 2) := by
  have hp : Four.pack n n n = antipode hn := by
    apply Prod.ext <;> apply Fin.ext <;> exact Nat.mod_eq_of_lt (by omega)
  have hN : (sites n:ℝ) = side n ^ 2 := by simp [sites, side]
  rw [Four.green, hp, kernel_sum, hN, spectralAlt]
  congr 1
  apply centred_sum
  intro k
  change Four.coeff k.1 k.2 * (axis k.1 (antipode hn).1 0 * axis k.2 (antipode hn).1 0) = _
  rw [centred_axis hn, centred_axis hn, osc, centred_weight hn]
  exact mul_comm _ _

/-- The zero-frequency summand vanishes by the convention for division
by zero. All other summands carry the reciprocal of the spectral gap. -/
theorem origin_exact (hn : 0 < n) :
    Four.green n 0 0 = (∑ k : Point n, 1 / (1-theta k)) / side n ^ 2 - 1/(2*side n ^ 2) := by
  have hp : Four.pack n 0 0 = origin hn := by
    apply Prod.ext <;> apply Fin.ext <;> exact Nat.mod_eq_of_lt (by omega)
  have hN : (sites n:ℝ) = side n ^ 2 := by simp [sites, side]
  have hw (k : Point n) : wave k (origin hn) 0 = 1 := by simp [wave, axis, origin]
  rw [Four.green, hp, kernel_sum, hN, sum_div]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [hw, mul_one, coeff_theta, unitMass, hN, div_div, div_div, mul_comm]

/-- Reindexing the unsigned Fourier sum on the same integer rectangle. -/
theorem origin_rect (hn : 0 < n) :
    Four.green n 0 0 = (∑ p ∈ rect n ×ˢ rect n, weight n p) - 1/(2*side n ^ 2) := by
  have hp : Four.pack n 0 0 = origin hn := by
    apply Prod.ext <;> apply Fin.ext <;> exact Nat.mod_eq_of_lt (by omega)
  have hN : (sites n:ℝ) = side n ^ 2 := by simp [sites, side]
  have hw (k : Point n) : wave k (origin hn) 0 = 1 := by simp [wave, axis, origin]
  rw [Four.green, hp, kernel_sum, hN]
  congr 1
  apply centred_sum
  intro k
  rw [hw, mul_one, centred_weight hn]

#print axioms origin_rect
#print axioms antipode_exact
#print axioms origin_exact
end Meeting.Three
