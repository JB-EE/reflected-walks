import Source

/-!
# The quantitative first-hit estimate for a finite four-image model

The hypotheses specify the earlier kernel estimates, the first-coordinate
density bound and the representation of a signed contact. There is no
assumption on the average of the observable under the first-hit law.
-/
noncomputable section
namespace Meeting
open Finset ReflectedWalks.Parity
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
variable {h : Hit X A} {m : Window h}

/-- The data for a window of length T = L² and mass u = 1/T per torus site.
The stationary mass at a signed graph point is 1/(T N) = 2u². -/
structure System (m : Window h) where
  P : X → X → ℝ
  start : X → ℝ
  hit : X → Prop
  dec : DecidablePred hit
  occ : @Occupation X _ P start hit dec
  law : h.w = occ.w
  d : Sign → A → X
  diag : ∀ s a, hit (d s a)
  perm : ∀ a, Function.Bijective (m.shift a)
  factor : ∀ t < m.T, ∀ x s z,
    kernel P t x (d s (m.shift (h.a x) z)) = m.p t z * m.q t s x z
  μ : X → ℝ
  χ : X → ℝ
  C : ℝ
  δ : ℝ
  positive : 0 < δ
  scale : (m.T:ℝ) * h.u = 1
  uniform : ∀ s a, μ (d s a) = 2*h.u^2
  mix : Mixing P μ χ m.T C (Real.exp (-(δ / (m.T:ℝ))))
  centered : ∑ a, m.g a = 0

namespace System
variable (s : System m)

def tailCost (F : ℝ) := ((1+s.C)/2 + s.C*(1+s.δ⁻¹)) * (8*F)

theorem center : ∑ x, s.μ x * source s.d m.g x = 0 :=
  source_center _ _ _ _ s.uniform s.centered

theorem tail (F : ℝ) (hf : h.u * ∑ a, |m.g a| ≤ F) :
    ((1+s.C)/2 + s.C/(1-Real.exp (-(s.δ / (m.T:ℝ))))) *
      magnitude s.μ (source s.d m.g) ≤ s.tailCost F := by
  apply scaled_error m.time s.positive s.mix.C_nonneg
    (sum_nonneg fun y _ => mul_nonneg (s.mix.pos y) (abs_nonneg _))
  have e := source_size s.d m.g s.μ (2*h.u^2) s.mix.pos (fun i a => (s.uniform i a).le)
  calc
    _ ≤ (m.T:ℝ) * (4 * (2*h.u^2 * ∑ a, |m.g a|)) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = 8 * (h.u * ∑ a, |m.g a|) * ((m.T:ℝ)*h.u) := by ring
    _ ≤ _ := by rw [s.scale, mul_one]; linarith

/-- The two starting laws use the same transition estimate. A stationary
start has zero potential mean. A separated start needs an early-time bound. -/
def StartBound (K : ℝ) : Prop :=
  (s.start = s.μ ∧ Invariant s.P s.μ) ∨
    ∃ x : X, s.start = (fun y => if y = x then 1 else 0) ∧
      ∀ t < m.T, ∀ i a, |kernel s.P t x (s.d i a)| ≤ K * h.u^2

theorem initial (F K : ℝ) (hf : h.u * ∑ a, |m.g a| ≤ F) (hk : 0 ≤ K)
    (hs : s.StartBound K) :
    |avg s.start (potential s.P (source s.d m.g))| ≤ 4*K*F + s.tailCost F := by
  rcases hs with ⟨e, hi⟩ | ⟨x, e, hx⟩
  · rw [e, avg, stationary_zero hi s.center (converges (s.mix.mode s.center)), abs_zero]
    have fpos := (mul_nonneg h.unif (sum_nonneg fun a _ => abs_nonneg (m.g a))).trans hf
    have cpos := s.mix.C_nonneg
    have dpos := s.positive
    unfold tailCost
    positivity
  · rw [e]
    simp only [avg, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    have h₁ := (s.mix.short_bound s.center x).trans (s.tail F hf)
    have h₂ := corner_initial s.P s.d m.g x m.T (K*h.u^2) hx
    have hh : (m.T:ℝ) * (4 * (K*h.u^2 * ∑ a, |m.g a|)) ≤ 4*K*F := by
      calc
        _ = 4*K*(h.u*∑ a, |m.g a|) * ((m.T:ℝ)*h.u) := by ring
        _ ≤ _ := by rw [s.scale, mul_one]; exact mul_le_mul_of_nonneg_left hf (by positivity)
    have ht := abs_le.mp (h₂.trans hh)
    have he := abs_le.mp h₁
    rw [abs_le]
    constructor <;> linarith

theorem cost (F K : ℝ) (hf : h.u * ∑ a, |m.g a| ≤ F) (hk : 0 ≤ K)
    (hs : s.StartBound K) :
    |avg h.w m.weighted| ≤ 4*K*F + 2*s.tailCost F := by
  letI : DecidablePred s.hit := s.dec
  have flow : Balance s.P s.start h.w s.occ.v := by rw [s.law]; exact s.occ.flow
  have live (x : X) (hv : s.occ.v x ≠ 0) : source s.d m.g x = 0 := by
    apply live_source
    rintro i a rfl
    exact s.occ.live _ hv (s.diag i a)
  have e := m.weighted_bound _ _ _ _ _ _ _ _ _ flow live (s.mix.mode s.center)
    (fun x => (s.mix.mode_tail _ x).trans (s.tail F hf))
    (m.factor s.P s.d s.perm s.factor) (s.initial F K hf hk hs)
  linarith

/-- An explicit bound, independent of the elapsed horizon if the input
constants are uniform. -/
def budget (F K E M : ℝ) :=
  4*K*F + 2*s.tailCost F + 16*m.B*h.D*m.H + h.D*M + E^2

theorem rate (f v : A → ℝ) (centerValue G E M F K k n : ℝ)
    (hf : h.u * ∑ a, |m.g a| ≤ F) (hk : 0 ≤ K)
    (hs : s.StartBound K)
    (hg : ∀ x, h.w x ≠ 0 → |m.count x - (G + v (h.a x))| ≤ E)
    (hm : h.u * ∑ a, ((m.g a)^2 + (v a)^2) ≤ M)
    (hc : ∀ a, m.g a = f a - centerValue)
    (hn : 1 < n) (hk' : 0 < k) (growth : k * Real.log n ≤ G) :
    |avg h.w (fun x => f (h.a x)) - centerValue| ≤
      s.budget F K E M / (k * Real.log n) :=
  m.log_rate f v _ _ _ _ _ _ _ hg hm (s.cost F K hf hk hs) hc hn hk' growth

#print axioms center
#print axioms tail
#print axioms initial
#print axioms cost
#print axioms rate

end System
end Meeting
