import ScalarPower

/-!
# Survival from an averaged recurrence

Monotonicity bounds each individual term by its adjacent two-term averages.
The error in the resulting stable recursion has a uniform component and a
transient component. The latter is summed in full blocks of length m.
-/
noncomputable section
namespace Meeting.Seven
namespace Recurrence

variable {E S : ℕ → ℝ} {m : ℕ} {V M : ℝ}

private theorem early_bound (hmv : (m:ℝ) ≤ V) (hM : 0 < M)
    (hs : ∀ t, 0 ≤ S t ∧ S t ≤ 1) (ha : Antitone S)
    (step : ∀ t, E (t+1) = E t - S t) (init : |E 0 - M| ≤ V)
    (early : |E m - M*S m| ≤ 3*V) (t : ℕ) (ht : t ≤ m) :
    |E t - M*S t| ≤ 4*V := by
  have h : ∀ j : ℕ, E 0 - (j:ℝ) ≤ E j ∧ E j ≤ E 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [step, Nat.cast_succ]
      constructor <;> linarith only [ih.1, ih.2, (hs j).1, (hs j).2]
  have ht' : (t:ℝ) ≤ m := by exact_mod_cast ht
  have hv : 0 ≤ V := (Nat.cast_nonneg _).trans hmv
  rw [abs_le]
  constructor
  · linarith only [ht', hmv, hv, (h t).1, (abs_le.mp init).1,
      mul_le_mul_of_nonneg_left (hs t).2 hM.le]
  · linarith only [hmv, (h t).2, (h m).1, (abs_le.mp early).2,
      mul_le_mul_of_nonneg_left (ha ht) hM.le]

private theorem late_bound (hM : 0 < M)
    (hs : ∀ t, 0 ≤ S t ∧ S t ≤ 1) (ha : Antitone S)
    (step : ∀ t, E (t+1) = E t - S t)
    (late : ∀ k t : ℕ, (k+1)*m ≤ t →
      |(E t + E (t+1))/2 - M*((S t+S (t+1))/2)| ≤
        (5*((1:ℝ)/2)^k + 100*V/M)*V)
    (hscale : M ≤ V^2) (k t : ℕ) (ht : (k+1)*m+1 ≤ t) :
    |E t - M*S t| ≤ (1 - (1 - 1/M))*(101*V^2) + 5*((1:ℝ)/2)^k*V := by
  cases t with
  | zero => omega
  | succ t =>
    have hb : 1 + (5*((1:ℝ)/2)^k + 100*V/M)*V ≤
        (1 - (1 - 1/M))*(101*V^2) + 5*((1:ℝ)/2)^k*V := by
      have hh : 1 ≤ V^2/M := (one_le_div hM).mpr hscale
      simp only [div_eq_mul_inv] at hh ⊢
      linarith only [hh]
    apply le_trans _ hb
    rw [abs_le]
    constructor
    · have h := (abs_le.mp (late k t (by omega))).1
      linarith only [h, step t, (hs t).2,
        mul_le_mul_of_nonneg_left (ha (Nat.le_succ t)) hM.le]
    · have h := (abs_le.mp (late k (t+1) (by omega))).2
      linarith only [h, step (t+1), (hs (t+1)).2,
        mul_le_mul_of_nonneg_left (ha (Nat.le_succ (t+1))) hM.le]

private def err (E : ℕ → ℝ) (M : ℝ) (t : ℕ) :=
  M * |E t - E 0 * (1 - 1/M)^t|

private theorem err_step (hm2 : 2 ≤ M) (step : ∀ t, E (t+1) = E t - S t)
    (t : ℕ) :
    err E M (t+1) ≤ (1 - 1/M)*err E M t + |E t - M*S t| := by
  have hp : 0 < M := by linarith
  have hq : 0 ≤ 1 - 1/M := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  unfold err
  rw [step, pow_succ, ← abs_of_pos hp, ← abs_mul, ← abs_mul, abs_of_pos hp]
  rw [show M * (E t - S t - E 0 * ((1 - 1/M)^t * (1 - 1/M))) =
    (1 - 1/M) * (M * (E t - E 0 * (1 - 1/M)^t)) + (E t - M*S t) by
      field_simp [hp.ne']
      ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hq]

private theorem grow {Z R : ℕ → ℝ} {q B Y F : ℝ} {t : ℕ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hy : 0 ≤ Y) (hf : 0 ≤ F)
    (step : ∀ j, Z (j+1) ≤ q * Z j + R j) (base : Z t ≤ B + Y)
    (j : ℕ) (hR : ∀ i : ℕ, i < j → R (t+i) ≤ (1-q)*B + F) :
    Z (t+j) ≤ B + (Y + (j:ℝ)*F) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    have hi := ih fun i hi => hR i (by omega)
    rw [← Nat.add_assoc, Nat.cast_succ]
    apply (step (t+j)).trans
    have hu := mul_le_mul_of_nonneg_right hq' (show 0 ≤ Y + (j:ℝ)*F by positivity)
    linarith only [hu, mul_le_mul_of_nonneg_left hi hq, hR j (by omega)]

private theorem uniform_bound (hm : 0 < m) (hmv : (m:ℝ) ≤ V) (hv : 1 ≤ V)
    (hm2 : 2 ≤ M) (hs : ∀ t, 0 ≤ S t ∧ S t ≤ 1) (ha : Antitone S)
    (step : ∀ t, E (t+1) = E t - S t) (init : |E 0 - M| ≤ V)
    (early : |E m - M*S m| ≤ 3*V)
    (late : ∀ k t : ℕ, (k+1)*m ≤ t →
      |(E t + E (t+1))/2 - M*((S t+S (t+1))/2)| ≤
        (5*((1:ℝ)/2)^k + 100*V/M)*V)
    (hscale : M ≤ V^2) (t : ℕ) (ht : m+1 ≤ t) :
    err E M t ≤ 130*V^2 := by
  have hp : 0 < M := by linarith
  have hv0 : 0 < V := by linarith
  have hq : 0 ≤ 1 - 1/M := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hq' : 1 - 1/M ≤ 1 := sub_le_self _ (by positivity)
  let B := 101*V^2
  let d (k : ℕ) := 5*((1:ℝ)/2)^k*V
  let Y (k : ℕ) := 8*V^2 + 10*(m:ℝ)*V*(1-((1:ℝ)/2)^k)
  have hy (k : ℕ) : 0 ≤ Y k := by
    have h : 0 ≤ 1-((1:ℝ)/2)^k :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    unfold Y
    positivity
  have base : err E M (m+1) ≤ B + Y 0 := by
    have hb : err E M 0 ≤ B + 0 := by
      simp [err, B]
      positivity
    have h := grow hq hq' (le_refl 0) (show 0 ≤ 4*V by positivity)
      (err_step hm2 step) hb (m+1) (by
        intro i hi
        rw [zero_add]
        apply (early_bound hmv hp hs ha step init early i (by omega)).trans
        exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hq') (by unfold B; positivity)))
    rw [zero_add, Nat.cast_add, Nat.cast_one] at h
    unfold Y
    rw [pow_zero]
    linarith only [h, mul_le_mul_of_nonneg_right hmv hv0.le, mul_le_mul_of_nonneg_right hv hv0.le]
  have block (k : ℕ) (hk : err E M (m+1+k*m) ≤ B + Y k) (j : ℕ) :
      err E M (m+1+k*m+j) ≤ B + (Y k + (j:ℝ)*d k) := by
    refine grow hq hq' (hy k) (show 0 ≤ d k by unfold d; positivity) (err_step hm2 step) hk j ?_
    intro i _
    apply late_bound hp hs ha step late hscale k
    rw [Nat.add_mul, one_mul]
    omega
  have blocks (k : ℕ) : err E M (m+1+k*m) ≤ B + Y k := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      apply (block k ih m).trans
      unfold Y d
      rw [pow_succ]
      exact le_of_eq (by ring)
  let r := t - (m+1)
  let k := r / m
  let j := r % m
  have hj : j ≤ m := (Nat.mod_lt r hm).le
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast hj
  have hr : m+1+k*m+j = t := by
    have he : j + k*m = r := by
      unfold k j
      rw [Nat.mul_comm, Nat.mod_add_div]
    unfold r at he
    omega
  have h := block k (blocks k) j
  rw [hr] at h
  have hmV := mul_le_mul_of_nonneg_right hmv hv0.le
  have hjd := mul_le_mul_of_nonneg_right hj' (show 0 ≤ d k by unfold d; positivity)
  have hdp : 0 ≤ (m:ℝ)*d k := by unfold d; positivity
  unfold B Y d at h
  unfold d at hjd hdp
  linarith only [h, hmV, hjd, hdp, sq_nonneg V]

end Recurrence

open Recurrence

/-- A geometric approximation to survival. The 1/M drift absorbs the
uniform two-term error; the block transient contributes at most O(V²/M²)
after accumulation, plus the final pointwise transient. -/
theorem recurrence {E S : ℕ → ℝ} {m : ℕ} {V M : ℝ}
    (hm : 0 < m) (hmv : (m:ℝ) ≤ V) (hv : 1 ≤ V) (hM : V ≤ M) (hm2 : 2 ≤ M)
    (hs : ∀ t, 0 ≤ S t ∧ S t ≤ 1) (ha : Antitone S)
    (step : ∀ t, E (t+1) = E t - S t) (init : |E 0 - M| ≤ V)
    (early : |E m - M*S m| ≤ 3*V)
    (late : ∀ k t : ℕ, (k+1)*m ≤ t →
      |(E t + E (t+1))/2 - M*((S t+S (t+1))/2)| ≤
        (5*((1:ℝ)/2)^k + 100*V/M)*V)
    (hscale : M ≤ V^2) (k t : ℕ) (ht : (k+1)*m+2 ≤ t) :
    |S t - E 0 / M * (1 - 1 / M)^t| ≤
      5000*(V/M)^2 + 20*((1:ℝ)/2)^k*(V/M) := by
  have hv0 : 0 < V := by linarith
  have hp : 0 < M := lt_of_lt_of_le hv0 hM
  have hmt : m+1 ≤ t := by rw [Nat.add_mul, one_mul] at ht; omega
  have h := uniform_bound hm hmv hv hm2 hs ha step init early late hscale t hmt
  have g := late_bound hp hs ha step late hscale k t (by omega)
  let r := ((1:ℝ)/2)^k
  let q := 1 - 1/M
  have hq : M*(1-q) = 1 := by unfold q; field_simp
  have g' : M*|E t - M*S t| ≤ 101*V^2 + 5*r*V*M := by
    apply (mul_le_mul_of_nonneg_left g hp.le).trans
    change M*((1-q)*(101*V^2) + 5*r*V) ≤ _
    rw [mul_add, ← mul_assoc, hq]
    exact le_of_eq (by ring)
  have he : M*|S t - E 0 / M * q^t| = |M*S t - E 0 * q^t| := by
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub,
      ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ (show 0 < M^2 by positivity)
  calc
    _ = M * |M*S t - E 0 * q^t| := by rw [sq, mul_assoc, he]
    _ ≤ M * (|M*S t - E t| + |E t - E 0 * q^t|) :=
      mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hp.le
    _ ≤ 101*V^2 + 5*r*V*M + 130*V^2 := by
      rw [mul_add, abs_sub_comm (M*S t)]
      exact add_le_add g' h
    _ ≤ 5000*V^2 + 20*r*V*M := by
      have hn : 0 ≤ r*V*M := by unfold r; positivity
      linarith only [hn, sq_nonneg V]
    _ = _ := by
      change _ = M^2 * (5000*(V/M)^2 + 20*r*(V/M))
      field_simp [hp.ne']
      ring

#print axioms recurrence
end Meeting.Seven
