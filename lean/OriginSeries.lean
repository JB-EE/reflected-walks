import OriginConverge
import Refine

/-!
# From convergence of the rectangular remainder to constant terms for the means

The corrected square sums telescope with a reciprocal error. Omitting the
two positive edges changes the square sum by at most 5/n. The two limits
give the constant at the origin, and the trace and antipode estimates then
give both initial laws with a common quantitative error.
-/

noncomputable section
namespace Meeting.Three
open Real Finset Filter Meeting.Four

variable {n m : ℕ}

/-- Telescope the correction over an arbitrary square annulus. -/
theorem shell_interval (hn : 0 < n) (hm : n ≤ m) :
    |corrected m - corrected n| ≤ (2 + 2*π) / (n:ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  let r (i : ℕ) : ℝ := 1 / (↑(n+i:ℕ) : ℝ)
  rw [show corrected (n+d) - corrected n = ∑ i ∈ range d,
    (corrected (n+(i+1)) - corrected (n+i)) from (sum_range_sub (fun i => corrected (n+i)) d).symm]
  calc
    _ ≤ ∑ i ∈ range d, |corrected (n+(i+1)) - corrected (n+i)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range d, (2+2*π) * (r i - r (i+1)) :=
      sum_le_sum fun i _ => step_bound (n := n+i) (by omega)
    _ = (2+2*π) * (r 0 - r d) := by rw [← mul_sum, sum_range_sub']
    _ ≤ (2+2*π) * r 0 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold r; positivity)) (by positivity)
    _ = _ := by rw [show r 0 = 1 / (n:ℝ) from rfl, ← mul_div_assoc, mul_one]

theorem corrected_limit :
    ∃ c C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |corrected n - c| ≤ C / log n := by
  apply refine_limit corrected (B := 2 + 2*π) (by positivity)
  intro n m k hm hk hn hkn
  have hmn : n ≤ m*n := Nat.le_mul_of_pos_left n hm
  have hk₂ : k^2 ≤ n := (Nat.pow_le_pow_right hk (show 2 ≤ 6 by decide)).trans hkn
  rw [abs_sub_comm]
  refine (shell_interval (by omega) hmn).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hk₂)

private theorem rect_subset (n : ℕ) : rect n ×ˢ rect n ⊆ box n := by
  have h : rect n ⊆ Icc (-(n:ℤ)) (n:ℤ) := Icc_subset_Icc le_rfl (by omega)
  exact product_subset_product h h

private theorem rim_count (n : ℕ) :
    (#(box n \ (rect n ×ˢ rect n)):ℝ) = 4*(n:ℝ) + 1 := by
  have h : #(Icc (-(n:ℤ)) (n:ℤ)) = 2*n+1 := by rw [Int.card_Icc]; omega
  rw [card_sdiff (rect_subset n), Nat.cast_sub (card_le_card (rect_subset n)),
    box, card_product, card_product, h, rect_card]
  push_cast
  ring

/-- The omitted positive edges cost at most 5/n for every positive size. -/
theorem rim_rate (hn : 0 < n) :
    |(∑ p ∈ rect n ×ˢ rect n, w p) - S n| ≤ 5 / (n:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [abs_sub_comm, S, ← sum_sdiff_eq_sub (rect_subset n)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ box n \ (rect n ×ˢ rect n), 1/(n:ℝ)^2 := by
      apply sum_le_sum
      rintro ⟨i,j⟩ hp
      simp only [mem_sdiff, box, rect, mem_product, mem_Icc] at hp
      rw [abs_of_nonneg (by unfold w; positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      dsimp only
      rcases (show i = n ∨ j = n by omega) with rfl|rfl
      · rw [Int.cast_natCast]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [Int.cast_natCast]
        exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, rim_count, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- The two convergent remainders determine the origin constant. -/
theorem series_green [NeZero (2*n)] (hn : 1 < n) {a b A B : ℝ}
    (ha : |corrected n - a| ≤ A / log n) (hb : |regular n - b| ≤ B / log n) :
    |green n 0 0 - (2 * log n / π + (a / π^2 + b))| ≤
      (B + (5+A)/π^2 + 1) / log n := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < n := by omega
  have hl := log_pos hn'
  have hlog := log_le_self (Nat.cast_nonneg n)
  let R := ∑ p ∈ rect n ×ˢ rect n, w p
  have hr : |R - S n + (corrected n - a)| ≤ (5+A) / log n := by
    rw [add_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ ha)
    exact (rim_rate hp).trans (div_le_div_of_nonneg_left (by norm_num) hl hlog)
  have hsmall : |1 / (2 * side n ^ 2)| ≤ 1 / log n := by
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hl (by unfold side; nlinarith)
  have he : green n 0 0 - (2 * log n / π + (a / π^2 + b)) =
      regular n - b + (R - S n + (corrected n - a)) / π^2 - 1 / (2 * side n^2) := by
    have hπ : 2 * log n / π = 2 * π * log n / π^2 := by
      have := pi_pos
      field_simp
      ring
    rw [origin_rect hp, hπ]
    simp only [regular, errCell, sum_sub_distrib, ← sum_div, R, corrected]
    ring
  rw [he, add_div (B + (5+A)/π^2) 1, add_div B]
  refine (abs_sub _ _).trans (add_le_add ?_ hsmall)
  refine (abs_add_le _ _).trans (add_le_add hb ?_)
  rw [abs_div, abs_of_nonneg (sq_nonneg π), div_right_comm (5+A)]
  exact div_le_div_of_nonneg_right hr (sq_nonneg _)

/-- Quantitative asymptotics with a common constant from the two series. -/
theorem series_means
    (h : ∃ c C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |regular n - c| ≤ C / Real.log n) :
    ∃ c C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |stationaryMean n - (Real.log n/π+c)| ≤ C/Real.log n ∧
      |cornerMean n - (Real.log n/π+c+2*Real.log 2/π)| ≤ C/Real.log n := by
  obtain ⟨a,A,hA,ha⟩ := corrected_limit
  obtain ⟨b,B,hB,hb⟩ := h
  let c := (a / π^2 + b + 2/3) / 2
  let E := B + (5+A)/π^2 + 1
  let D := (E + boundC + 3) / 2
  have hc : 0 < antiC := by unfold antiC; positivity
  have hc' := boundC_pos
  have hd : 0 < D := by unfold D E; positivity
  refine ⟨c, D + (boundC + 4*antiC), by positivity, ?_⟩
  filter_upwards [ha,hb,eventually_gt_atTop 1] with n h₁ h₂ hn
  letI : NeZero (2*n) := ⟨by omega⟩
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl := log_pos hn'
  have hs : |stationaryMean n - (log n/π + c)| ≤ D / log n := by
    have hu : 3 / side n ≤ 3 / log n :=
      div_le_div_of_nonneg_left (by norm_num) hl
        (by unfold side; linarith [log_le_self (Nat.cast_nonneg n)])
    have hg : |green n 0 0 - (2 * log n / π + (a / π^2 + b))| ≤ E / log n :=
      series_green hn h₁ h₂
    obtain ⟨h₃,h₄⟩ := abs_le.mp hg
    obtain ⟨h₅,h₆⟩ := abs_le.mp (stationary_offset hn)
    rw [abs_le]
    unfold c D
    simp only [div_eq_mul_inv] at hu h₃ h₄ h₅ h₆ ⊢
    constructor <;> linarith only [hu,h₃,h₄,h₅,h₆]
  rw [add_div D]
  refine ⟨hs.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  have he : cornerMean n - (log n/π + c + 2*log 2/π) =
      stationaryMean n - (log n/π + c) + (gap n - 2*log 2/π) := by
    rw [gap_eq]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hs (gap_log_rate hn))

#print axioms shell_interval
#print axioms corrected_limit
#print axioms rim_rate
#print axioms series_green
#print axioms series_means
end Meeting.Three
