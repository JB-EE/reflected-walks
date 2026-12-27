import Averaging
import Occupation

/-!
# Marked contacts on the four signed diagonals

The map d records a state for each sign and torus site. It need not be
injective. The delta sums keep every copy of the same state.
-/
noncomputable section
namespace Meeting
open Finset ReflectedWalks.Parity
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq X]

def source (d : Sign → A → X) (g : A → ℝ) (x : X) :=
  ∑ s, ∑ a, if d s a = x then g a else 0

omit [Fintype X] in
theorem live_source (d : Sign → A → X) (g : A → ℝ) (x : X)
    (off : ∀ s a, d s a ≠ x) : source d g x = 0 := by
  simp [source, off]

theorem source_sum (d : Sign → A → X) (g : A → ℝ) (w : X → ℝ) :
    ∑ x, w x * source d g x = ∑ s, ∑ a, w (d s a) * g a := by
  simp only [source, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  simp

theorem source_center (d : Sign → A → X) (g : A → ℝ) (μ : X → ℝ)
    (u : ℝ) (equal : ∀ s a, μ (d s a) = u) (zero : ∑ a, g a = 0) :
    ∑ x, μ x * source d g x = 0 := by
  rw [source_sum]
  simp only [equal, ← mul_sum, zero, mul_zero, sum_const_zero]

theorem source_size (d : Sign → A → X) (g : A → ℝ) (w : X → ℝ)
    (u : ℝ) (hw : ∀ x, 0 ≤ w x) (bound : ∀ s a, w (d s a) ≤ u) :
    magnitude w (source d g) ≤ 4 * (u * ∑ a, |g a|) := by
  have ha (x : X) : |source d g x| ≤ source d (fun a => |g a|) x := by
    unfold source
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun s _ => ?_
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun a _ => ?_
    by_cases h : d s a = x <;> simp [h]
  calc
    _ ≤ ∑ x, w x * source d (fun a => |g a|) x :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ha x) (hw x)
    _ = _ := source_sum _ _ _
    _ ≤ ∑ _s : Sign, ∑ a, u * |g a| := sum_le_sum fun s _ =>
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (bound s a) (abs_nonneg _)
    _ = _ := by simp [← mul_sum, Sign]

theorem early_contact (P : X → X → ℝ) (d : Sign → A → X) (g : A → ℝ)
    (x : X) (t : ℕ) (u : ℝ) (bound : ∀ s a, |ReflectedWalks.Parity.kernel P t x (d s a)| ≤ u) :
    |iter P (source d g) t x| ≤ 4 * (u * ∑ a, |g a|) := by
  rw [kernel_apply, source_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ _s : Sign, ∑ a, u * |g a|) ?_ ?_
  · refine sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum fun a _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bound s a) (abs_nonneg _)
  · simp [← mul_sum, Sign]

theorem corner_initial (P : X → X → ℝ) (d : Sign → A → X) (g : A → ℝ)
    (x : X) (T : ℕ) (u : ℝ)
    (bound : ∀ t < T, ∀ s a, |ReflectedWalks.Parity.kernel P t x (d s a)| ≤ u) :
    |short P (source d g) T x| ≤ (T:ℝ) * (4 * (u * ∑ a, |g a|)) := by
  unfold short
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun t ht => early_contact P d g x t u
    (bound t (mem_range.mp ht))).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

variable [DecidableEq A] {h : Hit X A} (m : Window h)

/-- The transition hypothesis is the ordinary product kernel, evaluated
only at signed collision sites, for unrestricted evolution from x. -/
theorem Window.factor (P : X → X → ℝ) (d : Sign → A → X)
    (perm : ∀ a, Function.Bijective (m.shift a))
    (step : ∀ t < m.T, ∀ x s z,
      ReflectedWalks.Parity.kernel P t x (d s (m.shift (h.a x) z)) = m.p t z * m.q t s x z)
    (t : ℕ) (ht : t < m.T) (x : X) :
    iter P (source d m.g) t x = ∑ s, m.raw t s x := by
  rw [kernel_apply, source_sum]
  apply sum_congr rfl
  intro s _
  let e := Equiv.ofBijective _ (perm (h.a x))
  rw [← Equiv.sum_comp e (fun a => ReflectedWalks.Parity.kernel P t x (d s a) * m.g a)]
  unfold raw
  apply sum_congr rfl
  intro z _
  change ReflectedWalks.Parity.kernel P t x (d s (m.shift (h.a x) z)) * _ = _
  rw [step t ht]
  rfl

#print axioms source_sum
#print axioms source_center
#print axioms source_size
#print axioms corner_initial
#print axioms Window.factor
end Meeting
