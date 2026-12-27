import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The period-two Poisson equation in Section 5

We average consecutive powers before summing. This cancels the alternating
part of the transition probabilities without assuming convergence of the
unsmoothed series. The finite identity is exact for every truncation time,
even or odd. All transition sums are over a finite state space.
-/

namespace ReflectedWalks.Parity

noncomputable section
open Filter Topology

variable {S : Type} [Fintype S]

def act (P : S → S → ℝ) (Y : S → ℝ) (x : S) : ℝ :=
  ∑ y, P x y * Y y

def iter (P : S → S → ℝ) (Y : S → ℝ) : ℕ → S → ℝ
  | 0 => Y
  | t + 1 => act P (iter P Y t)

def smooth (P : S → S → ℝ) (Y : S → ℝ) (t : ℕ) (x : S) : ℝ :=
  (iter P Y t x + iter P Y (t + 1) x) / 2

def short (P : S → S → ℝ) (Y : S → ℝ) (T : ℕ) (x : S) : ℝ :=
  ∑ t ∈ Finset.range T, iter P Y t x

def trunc (P : S → S → ℝ) (Y : S → ℝ) (T : ℕ) (x : S) : ℝ :=
  Y x / 2 + ∑ t ∈ Finset.range T, smooth P Y t x

def potential (P : S → S → ℝ) (Y : S → ℝ) (x : S) : ℝ :=
  Y x / 2 + ∑' t, smooth P Y t x

def Converges (P : S → S → ℝ) (Y : S → ℝ) : Prop :=
  ∀ x, Summable (fun t => smooth P Y t x)

section Identities

variable (P : S → S → ℝ) (Y : S → ℝ)

/-- Averaging consecutive powers changes the short sum by exactly half
the endpoint term. -/
theorem trunc_eq (T : ℕ) (x : S) :
    trunc P Y T x = short P Y T x + iter P Y T x / 2 := by
  unfold trunc short
  induction T with
  | zero => simp [iter]
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    unfold smooth at *
    linarith

theorem short_poisson (T : ℕ) (x : S) :
    short P Y T x - act P (short P Y T) x = Y x - iter P Y T x := by
  have hs : act P (short P Y T) x = ∑ t ∈ Finset.range T, iter P Y (t+1) x := by
    simp only [act, short, Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  rw [hs]
  unfold short
  have h := Finset.sum_range_sub (fun t => iter P Y t x) T
  rw [Finset.sum_sub_distrib, iter] at h
  linarith

/-- The truncation defect is itself the adjacent-time average. -/
theorem finite_poisson (T : ℕ) (x : S) :
    trunc P Y T x - act P (trunc P Y T) x = Y x - smooth P Y T x := by
  have ha : act P (trunc P Y T) x =
      act P (short P Y T) x + iter P Y (T+1) x / 2 := by
    simp only [iter, act, trunc_eq, mul_add, ← mul_div_assoc, Finset.sum_add_distrib,
      Finset.sum_div]
  rw [trunc_eq, ha]
  unfold smooth
  linarith [short_poisson P Y T x]

theorem trunc_tendsto (hc : Converges P Y) (x : S) :
    Tendsto (fun t => trunc P Y t x) atTop (𝓝 (potential P Y x)) :=
  tendsto_const_nhds.add (hc x).hasSum.tendsto_sum_nat

theorem poisson (hc : Converges P Y) (x : S) :
    potential P Y x - act P (potential P Y) x = Y x := by
  have ha : Tendsto (fun t => act P (trunc P Y t) x) atTop
      (𝓝 (act P (potential P Y) x)) :=
    tendsto_finset_sum Finset.univ
      (fun y _ => (trunc_tendsto P Y hc y).const_mul (P x y))
  have hb : Tendsto (fun t => Y x - smooth P Y t x) atTop (𝓝 (Y x - 0)) :=
    tendsto_const_nhds.sub (hc x).tendsto_atTop_zero
  rw [sub_zero] at hb
  exact tendsto_nhds_unique ((trunc_tendsto P Y hc x).sub ha)
    (hb.congr (fun t => (finite_poisson P Y t x).symm))

/-- On a live state the source vanishes. -/
theorem harmonic (hc : Converges P Y) (x : S) (live : Y x = 0) :
    act P (potential P Y) x = potential P Y x :=
  (sub_eq_zero.mp ((poisson P Y hc x).trans live)).symm

end Identities

/-! ## Quantitative control of the tail -/

/-- A projected version of the mixing bound. Only the centered observable
must have this estimate. The amplitude `b` can vary with the starting state. -/
structure ModeBound (P : S → S → ℝ) (Y : S → ℝ) (T : ℕ) (b : S → ℝ)
    (c r : ℝ) : Prop where
  c_nonneg : 0 ≤ c
  r_nonneg : 0 ≤ r
  r_lt_one : r < 1
  estimate : ∀ k : ℕ, ∀ x, |iter P Y (k + T) x - (-1 : ℝ) ^ (k + T) * b x| ≤ c * r ^ k

section Estimates

variable {P : S → S → ℝ} {Y : S → ℝ} {T : ℕ} {b : S → ℝ} {c r : ℝ}

theorem smooth_bound (h : ModeBound P Y T b c r) (k : ℕ) (x : S) :
    |smooth P Y (k + T) x| ≤ c * r ^ k := by
  have h₀ := abs_le.mp (h.estimate k x)
  have h₁ := abs_le.mp (h.estimate (k + 1) x)
  rw [show k + 1 + T = k + T + 1 by omega, pow_succ (-1 : ℝ)] at h₁
  have hp : c * r ^ (k + 1) ≤ c * r ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.r_nonneg h.r_lt_one.le
      (Nat.le_succ k)) h.c_nonneg
  unfold smooth
  rw [abs_le]
  constructor <;> linarith

theorem converges (h : ModeBound P Y T b c r) : Converges P Y := by
  intro x
  apply (summable_nat_add_iff T).mp
  exact Summable.of_norm_bounded (fun k => c * r ^ k)
    ((summable_geometric_of_lt_one h.r_nonneg h.r_lt_one).mul_left c)
    (fun k => by rw [Real.norm_eq_abs]; exact smooth_bound h k x)

theorem tail_bound (h : ModeBound P Y T b c r) (x : S) :
    |∑' k, smooth P Y (k + T) x| ≤ c / (1 - r) := by
  have hs : Summable (fun k => smooth P Y (k + T) x) :=
    (summable_nat_add_iff T).mpr (converges h x)
  have hn : Summable (fun k => ‖smooth P Y (k + T) x‖) := by
    simpa only [Real.norm_eq_abs] using hs.abs
  have hg := (summable_geometric_of_lt_one h.r_nonneg h.r_lt_one).mul_left c
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  calc
    _ ≤ ∑' k : ℕ, c * r ^ k := tsum_le_tsum
      (fun k => by rw [Real.norm_eq_abs]; exact smooth_bound h k x) hn hg
    _ = c / (1 - r) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one h.r_nonneg h.r_lt_one, div_eq_mul_inv]

/-- Explicit version of the O(1) truncation error, with no parity
restriction on T. For Section 5, |b| and c are O(1/T), 1-r is of order 1/T. -/
theorem short_error (h : ModeBound P Y T b c r) (x : S) :
    |potential P Y x - short P Y T x| ≤ (|b x| + c) / 2 + c / (1 - r) := by
  have ht : |iter P Y T x| ≤ |b x| + c := by
    have h₀ := h.estimate 0 x
    rw [zero_add, pow_zero, mul_one] at h₀
    have hb := abs_sub_le (iter P Y T x) ((-1 : ℝ) ^ T * b x) 0
    rw [sub_zero, sub_zero, abs_mul, abs_neg_one_pow, one_mul] at hb
    linarith
  have heq : potential P Y x - short P Y T x =
      iter P Y T x / 2 + ∑' k, smooth P Y (k + T) x := by
    unfold potential
    rw [← sum_add_tsum_nat_add T (converges h x), ← add_assoc]
    change trunc P Y T x + _ - _ = _
    rw [trunc_eq]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (tail_bound h x))
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem ModeBound.residual (h : ModeBound P Y T b c r) (x : S) :
    Summable (fun t => iter P Y t x - (-1 : ℝ) ^ t * b x) := by
  apply (summable_nat_add_iff T).mp
  exact Summable.of_norm_bounded (fun k => c * r ^ k)
    ((summable_geometric_of_lt_one h.r_nonneg h.r_lt_one).mul_left c)
    (fun k => by rw [Real.norm_eq_abs]; exact h.estimate k x)

/-- The mixing estimate itself forces the alternating amplitude to
satisfy the eigenvector equation. This also covers zero amplitude. -/
theorem ModeBound.flip (h : ModeBound P Y T b c r) (x : S) :
    act P b x = -b x := by
  let E := fun t y => iter P Y t y - (-1 : ℝ) ^ t * b y
  have ht (y : S) : Tendsto (fun t => E t y) atTop (𝓝 0) :=
    (h.residual y).tendsto_atTop_zero
  have hp : Tendsto (fun t => act P (E t) x) atTop (𝓝 (∑ y, P x y * 0)) :=
    tendsto_finset_sum Finset.univ (fun y _ => (ht y).const_mul (P x y))
  simp only [mul_zero, Finset.sum_const_zero] at hp
  have he (t : ℕ) : |E (t + 1) x - act P (E t) x| = |act P b x + b x| := by
    have e : act P (E t) x = act P (iter P Y t) x - (-1 : ℝ)^t * act P b x := by
      simp only [E, act, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun z _ => by ring
    have f : E (t + 1) x - act P (E t) x = (-1 : ℝ)^t * (act P b x + b x) := by
      rw [e]
      unfold E
      rw [iter, pow_succ]
      ring
    rw [f, abs_mul, abs_neg_one_pow, one_mul]
  have hz : Tendsto (fun t => |E (t+1) x - act P (E t) x|) atTop (𝓝 |(0 : ℝ) - 0|) :=
    (((ht x).comp (tendsto_add_atTop_nat 1)).sub hp).abs
  rw [sub_zero, abs_zero] at hz
  have eq : |act P b x + b x| = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr (fun t => (he t).symm)) hz
  exact eq_neg_of_add_eq_zero_left (abs_eq_zero.mp eq)

/-- The smoothed series agrees with the parity-subtracted formula
in the paper. Here b is βχ and Pb = -b. -/
theorem mode_formula (h : ModeBound P Y T b c r)
    (x : S) :
    Summable (fun t => iter P (fun y => Y y - b y) t x) ∧
      potential P Y x = b x / 2 + ∑' t, iter P (fun y => Y y - b y) t x := by
  let F := fun t y => iter P (fun z => Y z - b z) t y
  have hf (t : ℕ) (y : S) : F t y = iter P Y t y - (-1 : ℝ) ^ t * b y := by
    induction t generalizing y with
    | zero => simp [F, iter]
    | succ t ih =>
      change act P (F t) y = act P (iter P Y t) y - (-1 : ℝ) ^ (t+1) * b y
      have e : act P (F t) y = act P (iter P Y t) y - (-1 : ℝ)^t * act P b y := by
        simp only [act, ih, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [e, h.flip, pow_succ]
      ring
  have hs : Summable (fun t => F t x) := by
    simp only [hf]
    exact h.residual x
  refine ⟨hs, ?_⟩
  have he (t : ℕ) : smooth P Y t x = (F t x + F (t+1) x) / 2 := by
    rw [smooth, hf, hf, pow_succ]
    ring
  have ht := sum_add_tsum_nat_add 1 hs
  rw [Finset.sum_range_one, hf, iter, pow_zero, one_mul] at ht
  change potential P Y x = b x / 2 + ∑' t, F t x
  simp only [potential, he, tsum_div_const, tsum_add hs ((summable_nat_add_iff 1).mpr hs)]
  linarith

end Estimates

/-! ## From the entrywise transition estimate (mix) to ModeBound -/

def magnitude (μ Y : S → ℝ) : ℝ := ∑ y, μ y * |Y y|

def amplitude (μ χ Y : S → ℝ) (x : S) : ℝ :=
  χ x * ∑ y, μ y * χ y * Y y

def periodic (μ χ : S → ℝ) (t : ℕ) (x y : S) : ℝ :=
  μ y * (1 + (-1 : ℝ) ^ t * χ x * χ y)

section Transition

variable [DecidableEq S]

def kernel (P : S → S → ℝ) (t : ℕ) (x y : S) : ℝ :=
  iter P (fun z => if z = y then 1 else 0) t x

theorem kernel_apply (P : S → S → ℝ) (Y : S → ℝ) (t : ℕ) (x : S) :
    iter P Y t x = ∑ y, kernel P t x y * Y y := by
  induction t generalizing x with
  | zero => simp [kernel, iter]
  | succ t ih =>
    rw [iter, act]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [kernel, iter, act, Finset.sum_mul, mul_assoc]

/-- With the time origin shifted to T, (mix) is a geometric bound
in k with ratio r = exp(-c₀/T). The uniform law is a special case. -/
structure Mixing (P : S → S → ℝ) (μ χ : S → ℝ) (T : ℕ) (C r : ℝ) : Prop where
  pos : ∀ y, 0 ≤ μ y
  parity : ∀ y, |χ y| ≤ 1
  C_nonneg : 0 ≤ C
  r_nonneg : 0 ≤ r
  r_lt_one : r < 1
  entry : ∀ k : ℕ, ∀ x y, |kernel P (k + T) x y - periodic μ χ (k + T) x y| ≤
    C * r ^ k * μ y

variable {P : S → S → ℝ} {μ χ Y : S → ℝ} {T : ℕ} {C r : ℝ}

omit [DecidableEq S] in
theorem periodic_centered (center : ∑ y, μ y * Y y = 0) (χ : S → ℝ) (t : ℕ) (x : S) :
    ∑ y, periodic μ χ t x y * Y y = (-1 : ℝ) ^ t * amplitude μ χ Y x := by
  calc
    _ = (∑ y, μ y * Y y) + (-1 : ℝ) ^ t * amplitude μ χ Y x := by
      simp only [amplitude, periodic, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by rw [center, zero_add]

theorem Mixing.amplitude_bound (h : Mixing P μ χ T C r) (Y : S → ℝ) (x : S) :
    |amplitude μ χ Y x| ≤ magnitude μ Y := by
  rw [amplitude, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (h.parity x)).trans ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro y _
  rw [abs_mul, abs_mul, abs_of_nonneg (h.pos y)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h.pos y) (h.parity y))
    (abs_nonneg _)

theorem Mixing.mode (h : Mixing P μ χ T C r) (center : ∑ y, μ y * Y y = 0) :
    ModeBound P Y T (amplitude μ χ Y) (C * magnitude μ Y) r := by
  have hm : 0 ≤ magnitude μ Y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (h.pos y) (abs_nonneg _)
  refine ⟨mul_nonneg h.C_nonneg hm, h.r_nonneg, h.r_lt_one, ?_⟩
  intro k x
  rw [kernel_apply, ← periodic_centered center, ← Finset.sum_sub_distrib]
  have he : C * magnitude μ Y * r ^ k =
      ∑ y, C * r ^ k * μ y * |Y y| := by
    simp only [magnitude, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro y _
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h.entry k x y) (abs_nonneg _)

theorem Mixing.mode_tail (h : Mixing P μ χ T C r) (Y : S → ℝ) (x : S) :
    (|amplitude μ χ Y x| + C * magnitude μ Y) / 2 + C * magnitude μ Y / (1 - r) ≤
      ((1 + C) / 2 + C / (1 - r)) * magnitude μ Y := by
  have he : ((1 + C) / 2 + C / (1 - r)) * magnitude μ Y =
      (magnitude μ Y + C * magnitude μ Y) / 2 + C * magnitude μ Y / (1 - r) := by ring
  rw [he]
  exact add_le_add
    (div_le_div_of_nonneg_right (add_le_add (h.amplitude_bound Y x) le_rfl)
      (by norm_num : (0 : ℝ) ≤ 2)) le_rfl

theorem Mixing.short_bound (h : Mixing P μ χ T C r) (center : ∑ y, μ y * Y y = 0)
    (x : S) : |potential P Y x - short P Y T x| ≤
      ((1 + C) / 2 + C / (1 - r)) * magnitude μ Y :=
  (short_error (h.mode center) x).trans (h.mode_tail Y x)

end Transition


/-- Geometric-series factor at the exponential rate in (mix). -/
theorem exp_factor {a : ℝ} (ha : 0 < a) :
    (1 - Real.exp (-a))⁻¹ ≤ 1 + a⁻¹ := by
  have he : (a + 1) * Real.exp (-a) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos a), one_mul]
    exact Real.add_one_le_exp a
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr)]
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc, mul_add, mul_one, mul_inv_cancel₀ ha.ne']
  linarith

/-- Uniformity as the grid grows. A bound on T times the source's
absolute mean suffices when the mixing ratio is exp(-δ/T). -/
theorem scaled_error {T : ℕ} {C δ m A : ℝ} (ht : 0 < T) (hd : 0 < δ)
    (hc : 0 ≤ C) (hm : 0 ≤ m) (hA : (T : ℝ) * m ≤ A) :
    ((1 + C) / 2 + C / (1 - Real.exp (-(δ / (T : ℝ))))) * m ≤
      ((1 + C) / 2 + C * (1 + δ⁻¹)) * A := by
  have ht1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have htp : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one ht1
  have hr := exp_factor (div_pos hd htp)
  rw [inv_div, div_eq_mul_inv] at hr
  have hc1 : 0 ≤ (1 + C) / 2 := by positivity
  calc
    _ ≤ ((1 + C) / 2 + C * (1 + (T : ℝ) * δ⁻¹)) * m := by
      rw [div_eq_mul_inv C]
      exact mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hc)) hm
    _ ≤ ((1 + C) / 2 + C * (1 + δ⁻¹)) * ((T : ℝ) * m) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hm
      linarith only [mul_le_mul_of_nonneg_left ht1 (add_nonneg hc1 hc)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)

/-! ## Mean of the potential under an invariant initial law -/

def Invariant (P : S → S → ℝ) (μ : S → ℝ) : Prop :=
  ∀ y, ∑ x, μ x * P x y = μ y

variable {P : S → S → ℝ} {μ Y : S → ℝ}

theorem Invariant.iter_mean (h : Invariant P μ) (Y : S → ℝ) (t : ℕ) :
    ∑ x, μ x * iter P Y t x = ∑ x, μ x * Y x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [iter, act, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    unfold Invariant at h
    simpa only [← Finset.sum_mul, h] using ih

theorem stationary_zero (h : Invariant P μ) (center : ∑ x, μ x * Y x = 0)
    (hc : Converges P Y) : ∑ x, μ x * potential P Y x = 0 := by
  have hfin (T : ℕ) : ∑ x, μ x * trunc P Y T x = 0 := by
    simp only [trunc_eq, short, mul_add, ← mul_div_assoc, Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm, h.iter_mean Y T, center]
    simp only [h.iter_mean, center, Finset.sum_const_zero, zero_div, add_zero]
  have hlim : Tendsto (fun t => ∑ x, μ x * trunc P Y t x) atTop
      (𝓝 (∑ x, μ x * potential P Y x)) :=
    tendsto_finset_sum Finset.univ
      (fun x _ => (trunc_tendsto P Y hc x).const_mul (μ x))
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun t => (hfin t).symm))

#print axioms trunc_eq
#print axioms finite_poisson
#print axioms poisson
#print axioms harmonic
#print axioms converges
#print axioms short_error
#print axioms ModeBound.flip
#print axioms mode_formula
#print axioms Mixing.mode
#print axioms Mixing.mode_tail
#print axioms Mixing.short_bound
#print axioms scaled_error
#print axioms stationary_zero

end
end ReflectedWalks.Parity
