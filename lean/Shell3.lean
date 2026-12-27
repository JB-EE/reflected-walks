import Common3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The unsigned sum on a square annulus

Growing the square by one layer adds four copies of an edge, counting
each corner once. Compare each edge with the primitive arctan, and
sum the resulting errors with the aid of a telescoping reciprocal.
-/
noncomputable section
namespace Meeting.Three
open Finset Real

private def lineSum (n : ℕ) (f : ℤ → ℝ) : ℝ :=
  ∑ i ∈ Icc (-(n:ℤ)) (n:ℤ), f i

private theorem lineSum_succ (n : ℕ) (f : ℤ → ℝ) :
    lineSum (n+1) f = lineSum n f + f (↑(n+1:ℕ)) + f (-↑(n+1:ℕ)) := by
  have ha : Icc (-↑(n+1:ℕ) : ℤ) ↑(n+1:ℕ) =
      insert (-↑(n+1:ℕ)) (insert ↑(n+1:ℕ) (Icc (-(n:ℤ)) (n:ℤ))) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  unfold lineSum
  rw [ha, sum_insert, sum_insert]
  · ring
  · simp only [mem_Icc]
    omega
  · simp only [mem_insert, mem_Icc]
    omega

private theorem lineSum_even (n : ℕ) (f : ℤ → ℝ) (hf : ∀ i, f (-i) = f i) :
    lineSum n f = 2 * (∑ j ∈ range (n+1), f j) - f 0 := by
  induction n with
  | zero => simp [lineSum]; ring
  | succ n ih =>
    rw [lineSum_succ, hf, ih, sum_range_succ _ (n+1)]
    ring

private def g (m x : ℝ) : ℝ := 1 / (m^2 + x^2)

private theorem g_neg (m x : ℝ) : g m (-x) = g m x := by simp [g]
private theorem g_neg' (m x : ℝ) : g (-m) x = g m x := by simp [g]
private theorem g_comm (m x : ℝ) : g m x = g x m := by rw [g, g, add_comm]

private theorem square_eq (n : ℕ) :
    S n = lineSum n (fun x => lineSum n (fun y => g x y)) := by
  unfold S box lineSum
  rw [sum_product]
  rfl

private theorem layer (n : ℕ) :
    S (n+1) - S n =
    4 * lineSum n (fun j => g (↑(n+1:ℕ)) j) + 4 * g (↑(n+1:ℕ)) (↑(n+1:ℕ)) := by
  rw [square_eq, square_eq, lineSum_succ]
  simp only [lineSum_succ, Int.cast_neg, g_neg, g_neg', Int.cast_natCast]
  simp only [lineSum, sum_add_distrib, g_comm _ (↑(n+1:ℕ))]
  ring

private theorem g_zero (m : ℝ) : g m 0 = 1 / m^2 := by simp [g]

private theorem g_self (m : ℝ) : g m m = 1 / m^2 / 2 := by
  rw [g, ← mul_two, div_mul_eq_div_div]

private theorem layer_eq (n : ℕ) :
    S (n+1) - S n =
      8 * (∑ j ∈ range (n+1), g ↑(n+1:ℕ) j) - 2 / (↑(n+1:ℕ) : ℝ)^2 := by
  rw [layer, lineSum_even _ _ (by intro i; simp only [Int.cast_neg, g_neg])]
  simp only [Int.cast_natCast, Int.cast_zero, g_zero, g_self]
  ring

private def primitive (m x : ℝ) : ℝ := arctan (x/m) / m

private theorem primitive_deriv {m : ℝ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (primitive m) (g m x) x := by
  have hd := (((hasDerivAt_id' x).div_const m).arctan).div_const m
  have h : 1 / (1 + (x / m)^2) * (1 / m) / m = g m x := by
    unfold g
    have hm' : 0 < m^2 + x^2 := by positivity
    field_simp
    ring
  rw [h] at hd
  exact hd

private theorem g_anti {m a b : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hab : a ≤ b) :
    g m b ≤ g m a := by
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact add_le_add_left (pow_le_pow_left₀ ha hab 2) _

private theorem unit_bounds {m : ℝ} (hm : 0 < m) (j : ℕ) :
    g m ↑(j+1:ℕ) ≤ primitive m ↑(j+1:ℕ) - primitive m j ∧
    primitive m ↑(j+1:ℕ) - primitive m j ≤ g m j := by
  obtain ⟨x, ⟨ha, hb⟩, hx⟩ := exists_hasDerivAt_eq_slope (primitive m) (g m)
    (show (j : ℝ) < ↑(j+1:ℕ) by simp)
    (fun y _ => (primitive_deriv hm y).continuousAt.continuousWithinAt)
    (fun y _ => primitive_deriv hm y)
  rw [show (↑(j+1:ℕ) : ℝ) - j = 1 by simp, div_one] at hx
  rw [← hx]
  exact ⟨g_anti hm (le_trans (by positivity) ha.le) hb.le,
    g_anti hm (by positivity) ha.le⟩

private theorem edge_error (m : ℕ) (hm : 0 < m) :
    |8 * (∑ j ∈ range m, g m j) - 2 / (m:ℝ)^2 - 2 * π / m| ≤ 2 / (m:ℝ)^2 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let e (j : ℕ) := g m j - (primitive m ↑(j+1:ℕ) - primitive m j)
  have h₀ : 0 ≤ ∑ j ∈ range m, e j :=
    sum_nonneg fun j _ => sub_nonneg.mpr (unit_bounds hm' j).2
  have h₁ : (∑ j ∈ range m, e j) ≤ ∑ j ∈ range m, (g m j - g m ↑(j+1:ℕ)) :=
    sum_le_sum fun j _ => sub_le_sub_left (unit_bounds hm' j).1 _
  have he : (∑ j ∈ range m, e j) = (∑ j ∈ range m, g m j) - π / 4 / m := by
    unfold e
    rw [sum_sub_distrib, sum_range_sub (fun j => primitive m j)]
    simp only [primitive, Nat.cast_zero, div_self hm'.ne', arctan_one, zero_div,
      arctan_zero, sub_zero]
  rw [he] at h₀
  rw [he, sum_range_sub' (fun j => g m j), Nat.cast_zero, g_zero, g_self] at h₁
  apply abs_le.mpr
  simp only [div_eq_mul_inv] at h₀ h₁ ⊢
  constructor <;> linarith only [h₀, h₁]

private theorem layer_error (n : ℕ) :
    |S (n+1) - S n - 2 * π / (↑n+1)| ≤ 2 / (↑n+1 : ℝ)^2 := by
  rw [layer_eq]
  have h := edge_error (n+1) (by omega)
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem log_step {x : ℝ} (hx : 0 < x) :
    1 / (x+1) ≤ log (x+1) - log x ∧ log (x+1) - log x ≤ 1 / x := by
  have hp : 0 < x+1 := by positivity
  have h₁ := log_le_sub_one_of_pos (div_pos hx hp)
  have h₂ := log_le_sub_one_of_pos (div_pos hp hx)
  rw [log_div hx.ne' hp.ne', show x / (x+1) - 1 = -(1 / (x+1)) by field_simp] at h₁
  rw [log_div hp.ne' hx.ne', show (x+1) / x - 1 = 1/x by field_simp] at h₂
  exact ⟨by linarith only [h₁], h₂⟩

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    2 / (x+1)^2 ≤ 2 * (1 / x - 1 / (x+1)) := by
  have hp : 0 < x+1 := by positivity

  rw [show 1/x - 1/(x+1) = 1 / (x*(x+1)) by field_simp, ← mul_div_assoc, mul_one, sq]
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hx hp)
    (mul_le_mul_of_nonneg_right (by linarith) hp.le)

def corrected (n : ℕ) : ℝ := S n - 2 * π * log n

theorem step_bound {n : ℕ} (hn : 0 < n) :
    |corrected (n+1) - corrected n| ≤
      (2+2*π) * (1 / (n:ℝ) - 1 / (↑(n+1:ℕ) : ℝ)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hl, hu⟩ := log_step hn'
  have hp : 0 ≤ 2 * π := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hl hp
  have h₂ := mul_le_mul_of_nonneg_left hu hp
  obtain ⟨ha,hb⟩ := abs_le.mp (layer_error n)
  rw [← mul_one (2 * π), mul_div_assoc] at ha hb
  unfold corrected
  rw [Nat.cast_add, Nat.cast_one, abs_le]
  constructor <;> linarith only [ha,hb,h₁,h₂,reciprocal_step hn']

/-- The unsigned square annulus has mass 2π log 2 with an explicit error. -/
theorem shell_gap (M : ℕ) (hm : 0 < M) :
    |S (2*M) - S M - 2*π*log 2| ≤ (2+2*π) / (M:ℝ) := by
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  let d (i : ℕ) := corrected (M+(i+1)) - corrected (M+i)
  let r (i : ℕ) : ℝ := 1 / (↑(M+i:ℕ) : ℝ)
  have hs : (∑ i ∈ range M, d i) = S (2*M) - S M - 2*π*log 2 := by
    unfold d
    rw [sum_range_sub (fun i => corrected (M+i)), ← two_mul, Nat.add_zero,
      corrected, corrected, Nat.cast_mul, Nat.cast_ofNat, log_mul two_ne_zero hm'.ne']
    ring
  rw [← hs]
  calc
    _ ≤ ∑ i ∈ range M, |d i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range M, (2+2*π) * (r i - r (i+1)) :=
      sum_le_sum (fun i _ => step_bound (n := M+i) (by omega))
    _ = (2+2*π) * (r 0 - r M) := by rw [← mul_sum, sum_range_sub']
    _ ≤ (2+2*π) * r 0 := by
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold r; positivity)) (by positivity)
    _ = _ := by rw [show r 0 = 1 / (M:ℝ) by rfl, ← mul_div_assoc, mul_one]

/-- Starting at radius one, the sum of the shell errors is bounded by
a telescoping series whose first reciprocal is one. -/
theorem square_leading {n : ℕ} (hn : 0 < n) :
    |S n - 2*π*log n| ≤ 8 + 2*π := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let r (j : ℕ) : ℝ := 1 / (↑(j+1:ℕ) : ℝ)
  have h₁ : corrected 1 = 6 := by
    have h := layer_eq 0
    have h₀ : S 0 = 0 := by simp [S, box, w]
    rw [h₀] at h
    norm_num [g] at h
    simpa [corrected] using h
  have h₂ : |corrected (m+1) - corrected 1| ≤ 2 + 2*π := by
    rw [← sum_range_sub (fun j => corrected (j+1)) m]
    calc
      _ ≤ ∑ j ∈ range m, |corrected (j+1+1) - corrected (j+1)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range m, (2+2*π) * (r j - r (j+1)) :=
        sum_le_sum fun j _ => step_bound (n := j+1) (by omega)
      _ = (2+2*π) * (r 0 - r m) := by rw [← mul_sum, sum_range_sub']
      _ ≤ _ := by
        apply mul_le_of_le_one_right (by positivity)
        exact (sub_le_self _ (by unfold r; positivity)).trans (by simp [r])
  rw [h₁, abs_le] at h₂
  change |corrected (m+1)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h₂.1, h₂.2]

#print axioms square_leading
#print axioms shell_gap
#print axioms step_bound

end Meeting.Three
