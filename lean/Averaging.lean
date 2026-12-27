import Replacement
import Parity

/-!
# A quantitative version of the averaging step in Lemma 3

The proof separates the geometric and transition estimates from the
first-contact argument. All constants appear in the theorem statement.
-/
noncomputable section
namespace Meeting
open Finset ReflectedWalks.Parity
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
variable {h : Hit X A} (m : Window h)

private theorem product_error (g v e E : ℝ) (he : |e| ≤ E) :
    |g * (v + e)| ≤ g^2 + v^2 + E^2 := by
  have hsq : e^2 ≤ E^2 := by nlinarith [sq_abs e, abs_nonneg e]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (g-v), sq_nonneg (g+v), sq_nonneg (g-e),
    sq_nonneg (g+e), sq_nonneg v, sq_nonneg e]

/-- The boundary correction and the short Green tail are controlled
together. This estimate allows g and the trace v to be unbounded in n. -/
theorem Window.boundary (v : A → ℝ) (G E M : ℝ)
    (hg : ∀ x, h.w x ≠ 0 → |m.count x - (G + v (h.a x))| ≤ E)
    (hm : h.u * ∑ a, ((m.g a)^2 + (v a)^2) ≤ M) :
    |avg h.w (fun x => m.g (h.a x) * m.count x) -
      G * avg h.w (fun x => m.g (h.a x))| ≤ h.D * M + E^2 := by
  let f := fun x => m.g (h.a x) * (m.count x - G)
  let F := fun a => (m.g a)^2 + (v a)^2
  have e : avg h.w (fun x => m.g (h.a x) * m.count x) -
      G * avg h.w (fun x => m.g (h.a x)) = avg h.w f := by
    rw [avg, avg, avg, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by dsimp [f]; ring
  rw [e]
  calc
    _ ≤ avg h.w (fun x => |f x|) := abs_avg _ _ h.pos
    _ ≤ avg h.w (fun x => F (h.a x) + E^2) := by
      apply avg_mono h.pos
      intro x hw
      dsimp only [f, F]
      rw [show m.count x - G = v (h.a x) + (m.count x - (G + v (h.a x))) by ring]
      exact product_error _ _ _ _ (hg x hw)
    _ = avg h.w (fun x => F (h.a x)) + E^2 := by
      simp only [avg, mul_add, sum_add_distrib, ← sum_mul, h.mass, one_mul]
    _ ≤ _ := by
      have hd := h.dominate F (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      exact add_le_add (hd.trans (mul_le_mul_of_nonneg_left hm h.density)) (le_refl _)

/-- Sharp scaling of the error after summing over all four signs. -/
theorem Window.freeze_error :
    |avg h.w m.weighted - avg h.w (fun x => m.g (h.a x) * m.count x)| ≤
      16 * m.B * h.D * m.H := by
  rw [← avg_sub]
  exact (abs_avg _ _ h.pos).trans m.replace

/-- A sufficient estimate on the first few steps from a separated start.
Each time contributes at most J/T in absolute value. -/
theorem early_average (P : X → X → ℝ) (Y start : X → ℝ)
    (T : ℕ) (hT : 0 < T) (J : ℝ)
    (he : ∀ t < T, |avg start (iter P Y t)| ≤ J / (T:ℝ)) :
    |avg start (short P Y T)| ≤ J := by
  have e : avg start (short P Y T) = ∑ t ∈ range T, avg start (iter P Y t) := by
    simp only [avg, short, mul_sum]
    rw [sum_comm]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have tpos : (T:ℝ) ≠ 0 := by positivity
  refine (sum_le_sum fun t ht => he t (mem_range.mp ht)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ tpos]

/-- The same estimate covers the stationary and corner starts. The equation
for w,v is the first-hit occupation balance. The source is zero before a
hit. The factorization in post is for the unrestricted restarted walks. -/
theorem Window.weighted_bound
    (P : X → X → ℝ) (Y start visits b : X → ℝ) (c r J R : ℝ)
    (flow : Balance P start h.w visits)
    (zero : ∀ x, visits x ≠ 0 → Y x = 0)
    (mode : ModeBound P Y m.T b c r)
    (tail : ∀ x, (|b x| + c)/2 + c/(1-r) ≤ R)
    (post : ∀ t < m.T, ∀ x, iter P Y t x = ∑ s, m.raw t s x)
    (init : |avg start (potential P Y)| ≤ J) :
    |avg h.w m.weighted| ≤ J + R := by
  have eq : m.weighted = short P Y m.T := by
    funext x
    exact sum_congr rfl fun t ht => (post t (mem_range.mp ht) x).symm
  have stop := optional P start h.w visits (potential P Y) flow
    (fun x hv => harmonic P Y (converges mode) x (zero x hv))
  have e : |avg h.w (potential P Y) - avg h.w (short P Y m.T)| ≤ R :=
    avg_error h.pos h.mass (fun x _ => (short_error mode x).trans (tail x))
  rw [eq]
  rw [stop] at e
  exact (abs_le.mpr (by
    have he := abs_le.mp e
    have hi := abs_le.mp init
    constructor <;> linarith))

/-- The term G is the zero-displacement Green value. In the paper, v
is the three-term trace and g is centered. The logarithm appears only
when the lower bound on G is used. -/
theorem Window.averaging (v : A → ℝ) (G E M J : ℝ)
    (hg : ∀ x, h.w x ≠ 0 → |m.count x - (G + v (h.a x))| ≤ E)
    (hm : h.u * ∑ a, ((m.g a)^2 + (v a)^2) ≤ M)
    (hu : |avg h.w m.weighted| ≤ J) :
    |G * avg h.w (fun x => m.g (h.a x))| ≤
      J + 16 * m.B * h.D * m.H + h.D * M + E^2 := by
  have e := abs_le.mp (m.boundary v G E M hg hm)
  have a := abs_le.mp m.freeze_error
  have u := abs_le.mp hu
  rw [abs_le]
  constructor <;> linarith

theorem Window.log_rate (f v : A → ℝ) (center G E M J k n : ℝ)
    (hg : ∀ x, h.w x ≠ 0 → |m.count x - (G + v (h.a x))| ≤ E)
    (hm : h.u * ∑ a, ((m.g a)^2 + (v a)^2) ≤ M)
    (hu : |avg h.w m.weighted| ≤ J)
    (hc : ∀ a, m.g a = f a - center)
    (hn : 1 < n) (hk : 0 < k) (growth : k * Real.log n ≤ G) :
    |avg h.w (fun x => f (h.a x)) - center| ≤
      (J + 16 * m.B * h.D * m.H + h.D * M + E^2) / (k * Real.log n) := by
  have hp := mul_pos hk (Real.log_pos hn)
  have e : avg h.w (fun x => m.g (h.a x)) =
      avg h.w (fun x => f (h.a x)) - center := by
    simp only [hc]
    rw [avg_sub h.w (fun x => f (h.a x)) (fun _ => center), avg_const h.w h.mass]
  have a := m.averaging v G E M J hg hm hu
  rw [abs_mul, abs_of_pos (hp.trans_le growth), e] at a
  rw [le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_right growth (abs_nonneg _)).trans a

#print axioms Window.boundary
#print axioms Window.weighted_bound
#print axioms Window.log_rate
end Meeting
