import Lemma3
import Trace

/-!
# Application to the reflected square

The coefficient of the centered first-hit average can retain the whole
finite-window correction 4T/N = 8. Each first hit still has a single
probability weight. The potential counts every sign.
-/

noncomputable section
namespace Meeting
open Finset ReflectedWalks.Images
variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
  {h : Hit X (Point n)} {m : Window h} (s : System m)

/-- Exact finite-size inequality before taking a logarithmic lower bound. -/
theorem System.square_finite (b : X → Point n) (G : ℕ → ℕ → ℝ)
    (p : ℕ → ℕ → ℕ → ℝ) (N c r M F K : ℝ)
    (walk : m.TwoStep b G p N c r)
    (meet : ∀ x, s.hit x → project (h.a x) = project (b x))
    (hf : h.u * ∑ a, |m.g a| ≤ F) (hk : 0 ≤ K) (hs : s.StartBound K)
    (hm : h.u * ∑ a, ((m.g a)^2 + (trace G a)^2) ≤ M) :
    |(G 0 0 + 8) * avg h.w (fun x => m.g (h.a x))| ≤
      s.budget F K (4*(c/(1-r))) M := by
  letI : DecidablePred s.hit := s.dec
  have hx (x : X) (hw : h.w x ≠ 0) := meet x (s.occ.support x (by rwa [← s.law]))
  refine m.averaging (trace G) (G 0 0 + 8) _ _ _ ?_ hm (s.cost F K hf hk hs)
  intro x hw
  rw [add_right_comm (G 0 0) 8]
  exact m.trace_centered b G _ hx walk.short x hw

/-- The general centered test-function estimate, with the exact denominator. -/
theorem System.test_function (b : X → Point n) (G : ℕ → ℕ → ℝ)
    (p : ℕ → ℕ → ℕ → ℝ) (N c r M F K : ℝ)
    (walk : m.TwoStep b G p N c r)
    (meet : ∀ x, s.hit x → project (h.a x) = project (b x))
    (hf : h.u * ∑ a, |m.g a| ≤ F) (hk : 0 ≤ K) (hs : s.StartBound K)
    (hm : h.u * ∑ a, ((m.g a)^2 + (trace G a)^2) ≤ M)
    (f : Point n → ℝ) (hc : ∀ a, m.g a = f a - h.u * ∑ z, f z)
    (hg : 0 < G 0 0 + 8) :
    |avg h.w (fun x => f (h.a x)) - h.u * ∑ z, f z| ≤
      s.budget F K (4*(c/(1-r))) M / (G 0 0 + 8) := by
  have e := s.square_finite b G p N c r M F K walk meet hf hk hs hm
  have cent : avg h.w (fun x => m.g (h.a x)) =
      avg h.w (fun x => f (h.a x)) - h.u * ∑ z, f z := by
    simp only [hc]
    rw [avg_sub h.w (fun x => f (h.a x)) (fun _ => h.u * ∑ z, f z), avg_const h.w h.mass]
  rw [abs_mul, abs_of_pos hg, cent] at e
  rw [le_div_iff₀ hg, mul_comm]
  exact e

/-- A single uniform second-moment bound suffices for the trace. -/
theorem centered_moments {A : Type} [Fintype A] (f g : A → ℝ) (u M : ℝ)
    (hu : 0 ≤ u) (mass : (Fintype.card A : ℝ)*u = 1)
    (center : ∀ a, g a = f a - u * ∑ z, f z)
    (mom : u * ∑ a, (f a)^2 ≤ M) :
    u * ∑ a, |g a| ≤ 1 + M ∧ u * ∑ a, ((g a)^2 + (f a)^2) ≤ 2*M := by
  have var : u * ∑ a, (g a)^2 = u * ∑ a, (f a)^2 - (u * ∑ z, f z)^2 := by
    simp only [center, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum]
    linear_combination (u * ∑ z, f z)^2 * mass
  have mg : u * ∑ a, (g a)^2 ≤ M :=
    var.trans_le ((sub_le_self _ (sq_nonneg _)).trans mom)
  constructor
  · have e : ∑ a, |g a| ≤ ∑ a, (1 + (g a)^2) := by
      apply sum_le_sum
      intro a _
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (g a + 1), sq_nonneg (g a - 1)]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at e
    have h₀ := mul_le_mul_of_nonneg_left e hu
    rw [mul_add, mul_comm u (Fintype.card A : ℝ), mass] at h₀
    exact h₀.trans (by linarith)
  · rw [sum_add_distrib, mul_add]
    linarith

/-- Section 5, the estimate for the trace itself. The lower bound on G(0)
is the only step here that uses logarithmic growth. -/
theorem System.lemma3 (b : X → Point n) (G : ℕ → ℕ → ℝ)
    (p : ℕ → ℕ → ℕ → ℝ) (N c r M K k : ℝ)
    (walk : m.TwoStep b G p N c r)
    (meet : ∀ x, s.hit x → project (h.a x) = project (b x))
    (hk : 0 ≤ K) (hs : s.StartBound K)
    (size : m.T = (2*n)^2)
    (hc : ∀ a, m.g a = trace G a - h.u * ∑ z : Point n, trace G z)
    (hm : h.u * ∑ a : Point n, (trace G a)^2 ≤ M)
    (hn : 1 < n) (hk' : 0 < k) (growth : k * Real.log n ≤ G 0 0) :
    |avg h.w (fun x => trace G (h.a x)) - h.u * ∑ a : Point n, trace G a| ≤
      s.budget (1+M) K (4*(c/(1-r))) (2*M) / (k * Real.log n) := by
  have card : Fintype.card (Point n) = m.T := by
    simp only [Point, Fintype.card_prod, Fintype.card_fin, size, sq]
  have mass : (Fintype.card (Point n) : ℝ)*h.u = 1 := by rw [card, s.scale]
  obtain ⟨hf, hM⟩ := centered_moments _ _ _ _ h.unif mass hc hm
  have hnr : (1:ℝ) < n := by exact_mod_cast hn
  have e := s.square_finite b G p N c r _ _ K walk meet hf hk hs hM
  have cent : avg h.w (fun x => m.g (h.a x)) =
      avg h.w (fun x => trace G (h.a x)) - h.u * ∑ z : Point n, trace G z := by
    simp only [hc]
    rw [avg_sub h.w (fun x => trace G (h.a x)) (fun _ => h.u * ∑ z : Point n, trace G z),
      avg_const h.w h.mass]
  have hp := mul_pos hk' (Real.log_pos hnr)
  have low : k * Real.log n ≤ G 0 0 + 8 := by linarith
  rw [abs_mul, abs_of_pos (hp.trans_le low), cent] at e
  rw [le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_right low (abs_nonneg _)).trans e

#print axioms centered_moments
#print axioms System.square_finite
#print axioms System.test_function
#print axioms System.lemma3

end Meeting
