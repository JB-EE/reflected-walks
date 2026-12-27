import Replacement
import Images

/-!
# The short contact sum at a first meeting (Section 5)

A centered Green series loses its tail on truncation. Returning to
uncentered transition probabilities adds T/N = 2 for each sign. The four
terms are summed with multiplicity, including at edges and corners.
-/
noncomputable section
namespace Meeting
open Finset ReflectedWalks.Images

variable {n : ℕ}

/-- Apply a kernel in unsigned coordinates to b − σa. A true bit
indicates a minus sign in that coordinate of σ. -/
def signedValue (K : ℕ → ℕ → ℝ) (s : Sign) (a b : Point n) : ℝ :=
  K (ReflectedWalks.Images.dist n b.1.val
      (if s.1 then ReflectedWalks.Images.flip n a.1.val else a.1.val))
    (ReflectedWalks.Images.dist n b.2.val
      (if s.2 then ReflectedWalks.Images.flip n a.2.val else a.2.val))

theorem sum_signedValue (K : ℕ → ℕ → ℝ) (a b : Point n) :
    ∑ s, signedValue K s a b = W K a b := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, signedValue, W,
    Bool.false_eq_true, ↓reduceIte]
  ring

theorem sum_signedValue_at_meeting (K : ℕ → ℕ → ℝ) (a b : Point n)
    (meet : project a = project b) :
    ∑ s, signedValue K s a b = K 0 0 + trace K a := by
  rw [sum_signedValue, W_at_meeting add_comm add_assoc K a b meet]

/-- The short sum differs from G + 2 by exactly the negative centered
tail. Here p t denotes the transition probability at time 2t. -/
theorem green_truncation (p : ℕ → ℝ) (T : ℕ) (N G : ℝ)
    (scale : (T : ℝ) / N = 2)
    (green : HasSum (fun t => p t - 1 / N) G) :
    (∑ t ∈ range T, p t) - (G + 2) = -(∑' k, (p (k + T) - 1 / N)) := by
  have he := (sum_add_tsum_nat_add T green.summable).trans green.tsum_eq
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_div_assoc, mul_one, scale] at he
  linarith

/-- A geometric bound starting at T ensures summability of the whole
centered series and gives an explicit one-sign truncation error. -/
theorem green_geometric (p : ℕ → ℝ) (T : ℕ) (N G c r : ℝ)
    (scale : (T : ℝ) / N = 2) (hr : 0 ≤ r) (hr' : r < 1)
    (green : G = ∑' t, (p t - 1 / N))
    (mix : ∀ k, |p (k + T) - 1 / N| ≤ c * r ^ k) :
    |(∑ t ∈ range T, p t) - (G + 2)| ≤ c / (1 - r) := by
  have hg := (hasSum_geometric_of_lt_one hr hr').mul_left c
  have bound (k : ℕ) : ‖p (k + T) - 1 / N‖ ≤ c * r ^ k := by
    rw [Real.norm_eq_abs]
    exact mix k
  have hs : Summable (fun t => p t - 1 / N) :=
    (summable_nat_add_iff T).mp (Summable.of_norm_bounded _ hg.summable bound)
  rw [green_truncation p T N G scale (green.symm ▸ hs.hasSum), abs_neg,
    ← Real.norm_eq_abs, div_eq_mul_inv c]
  exact tsum_of_norm_bounded hg bound

variable {X : Type} [Fintype X] {h : Hit X (Point n)} (m : Window h)

/-- A hypothesis on the four separate signed displacements. -/
def Window.ShortGreen (b : X → Point n) (K : ℕ → ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ x, h.w x ≠ 0 → ∀ s, |(∑ t ∈ range m.T, m.contacts t s x) -
    (signedValue K s (h.a x) (b x) + 2)| ≤ E

/-- The centering correction is exactly 8 across the four signs. -/
theorem Window.trace_centered (b : X → Point n) (K : ℕ → ℕ → ℝ) (E : ℝ)
    (meet : ∀ x, h.w x ≠ 0 → project (h.a x) = project (b x))
    (short : m.ShortGreen b K E) (x : X) (hx : h.w x ≠ 0) :
    |m.count x - (K 0 0 + trace K (h.a x) + 8)| ≤ 4 * E := by
  have e : ∑ s, (signedValue K s (h.a x) (b x) + 2) =
      K 0 0 + trace K (h.a x) + 8 := by
    rw [sum_add_distrib, sum_signedValue_at_meeting K _ _ (meet x hx)]
    simp only [sum_const, card_univ, Sign, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [count, sum_comm, ← e, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun s _ => short x hx s).trans_eq ?_
  simp only [sum_const, card_univ, Sign, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The trace hypothesis of Window.averaging with error 4(2 + E). -/
theorem Window.trace_bound (b : X → Point n) (K : ℕ → ℕ → ℝ) (E : ℝ)
    (meet : ∀ x, h.w x ≠ 0 → project (h.a x) = project (b x))
    (short : m.ShortGreen b K E) :
    ∀ x, h.w x ≠ 0 → |m.count x - (K 0 0 + trace K (h.a x))| ≤ 4 * (2 + E) := by
  intro x hx
  have he := abs_le.mp (m.trace_centered b K E meet short x hx)
  rw [abs_le]
  constructor <;> linarith

/-- The inputs from the two-step walk. The convolution identity is only
required during the window. The geometric estimate starts at its end.
Green values are needed only on displacements seen at a hit. -/
structure Window.TwoStep (b : X → Point n) (K : ℕ → ℕ → ℝ)
    (p : ℕ → ℕ → ℕ → ℝ) (N c r : ℝ) : Prop where
  scale : (m.T : ℝ) / N = 2
  r_nonneg : 0 ≤ r
  r_lt_one : r < 1
  convolution : ∀ x, h.w x ≠ 0 → ∀ s t, t < m.T →
    m.contacts t s x = signedValue (p (2*t)) s (h.a x) (b x)
  green : ∀ x, h.w x ≠ 0 → ∀ s, signedValue K s (h.a x) (b x) =
    ∑' t, (signedValue (p (2*t)) s (h.a x) (b x) - 1 / N)
  mixing : ∀ x, h.w x ≠ 0 → ∀ s k,
    |signedValue (p (2*(k + m.T))) s (h.a x) (b x) - 1 / N| ≤ c * r ^ k

variable {m : Window h} {b : X → Point n} {K : ℕ → ℕ → ℝ}
    {p : ℕ → ℕ → ℕ → ℝ} {N c r : ℝ}

theorem Window.TwoStep.short (walk : m.TwoStep b K p N c r) :
    m.ShortGreen b K (c / (1 - r)) := by
  intro x hx s
  rw [sum_congr rfl (fun t ht => walk.convolution x hx s t (mem_range.mp ht))]
  exact green_geometric (fun t => signedValue (p (2*t)) s (h.a x) (b x)) m.T N
    _ c r walk.scale walk.r_nonneg walk.r_lt_one (walk.green x hx s) (walk.mixing x hx s)

theorem Window.TwoStep.trace (walk : m.TwoStep b K p N c r)
    (meet : ∀ x, h.w x ≠ 0 → project (h.a x) = project (b x)) :
    ∀ x, h.w x ≠ 0 → |m.count x - (K 0 0 + trace K (h.a x))| ≤
      4 * (2 + c / (1 - r)) :=
  m.trace_bound b K _ meet walk.short

#print axioms sum_signedValue_at_meeting
#print axioms green_truncation
#print axioms green_geometric
#print axioms Window.trace_centered
#print axioms Window.trace_bound
#print axioms Window.TwoStep.short
#print axioms Window.TwoStep.trace

end Meeting
