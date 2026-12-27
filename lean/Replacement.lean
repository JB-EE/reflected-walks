import Hit
import Modulus

/-!
# The replacement of g(A_t) by g(A_0) in the short potential

Here x is the pair at the first hit and a x is the first torus position.
For each time, sign, state and first-walk displacement z, q is the probability
that the independently restarted second walk reaches that signed image.
The four sign choices stay separate even at a corner.
-/
noncomputable section
namespace Meeting
open Finset
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]

abbrev Sign := Bool × Bool

structure Window (h : Hit X A) where
  T : ℕ
  time : 0 < T
  p : ℕ → A → ℝ
  shift : A → A → A
  q : ℕ → Sign → X → A → ℝ
  g : A → ℝ
  r : A → ℝ
  B : ℝ
  H : ℝ
  bpos : 0 ≤ B
  hpos : 0 ≤ H
  ppos : ∀ t < T, ∀ z, 0 ≤ p t z
  mass : ∀ t < T, ∑ z, p t z = 1
  moment : ∀ t < T, ∑ z, p t z * (r z)^4 ≤ (t:ℝ)/(T:ℝ)
  kernel : ∀ t < T, ∀ s x z, |q t s x z| ≤ B / ((t:ℝ)+1)
  modulus : ∀ z, h.u * ∑ a, |g (shift a z) - g a| ≤ H * r z

variable {h : Hit X A} (m : Window h)

def Window.raw (t : ℕ) (s : Sign) (x : X) :=
  ∑ z, m.p t z * m.q t s x z * m.g (m.shift (h.a x) z)

def Window.contacts (t : ℕ) (s : Sign) (x : X) :=
  ∑ z, m.p t z * m.q t s x z

def Window.err (t : ℕ) (s : Sign) (x : X) :=
  m.raw t s x - m.g (h.a x) * m.contacts t s x

def Window.weighted (x : X) := ∑ t ∈ range m.T, ∑ s, m.raw t s x
def Window.count (x : X) := ∑ t ∈ range m.T, ∑ s, m.contacts t s x

theorem Window.by_shift (t : ℕ) (ht : t < m.T) (s : Sign) (z : A) :
    avg h.w (fun x => |m.q t s x z *
      (m.g (m.shift (h.a x) z) - m.g (h.a x))|) ≤
      (m.B / ((t:ℝ)+1)) * (h.D * (m.H * m.r z)) := by
  let f := fun a => |m.g (m.shift a z) - m.g a|
  have hB := m.bpos
  have hh := h.dominate f (fun _ => abs_nonneg _)
  have hf : avg h.w (fun x => f (h.a x)) ≤ h.D * (m.H * m.r z) :=
    hh.trans (mul_le_mul_of_nonneg_left (m.modulus z) h.density)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity :
    0 ≤ m.B / ((t:ℝ)+1)))
  unfold avg
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  dsimp only
  rw [abs_mul, mul_left_comm (m.B / _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (m.kernel t ht s x z) (abs_nonneg _)) (h.pos x)

theorem Window.one_sign (t : ℕ) (ht : t < m.T) (s : Sign) :
    avg h.w (fun x => |m.err t s x|) ≤
      m.B * h.D * m.H * (radius m.T t / ((t:ℝ)+1)) := by
  let F := fun z x => |m.q t s x z * (m.g (m.shift (h.a x) z) - m.g (h.a x))|
  have hp := m.ppos t ht
  have hB := m.bpos
  have hH := m.hpos
  have hD := h.density
  calc
    _ ≤ avg h.w (fun x => ∑ z, m.p t z * F z x) := by
      apply avg_mono h.pos
      intro x _
      unfold err raw contacts
      rw [mul_sum, ← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun z _ => ?_
      rw [show m.p t z * m.q t s x z * m.g (m.shift (h.a x) z) -
            m.g (h.a x) * (m.p t z * m.q t s x z) =
          m.p t z * (m.q t s x z * (m.g (m.shift (h.a x) z) - m.g (h.a x))) by ring,
          abs_mul, abs_of_nonneg (hp z)]
    _ = ∑ z, m.p t z * avg h.w (F z) := by
      simp only [avg, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ ≤ ∑ z, m.p t z * (m.B / ((t:ℝ)+1) * (h.D * (m.H * m.r z))) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (m.by_shift t ht s z) (hp z)
    _ = (m.B * h.D * m.H / ((t:ℝ)+1)) * ∑ z, m.p t z * m.r z := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    _ ≤ (m.B * h.D * m.H / ((t:ℝ)+1)) * radius m.T t :=
      mul_le_mul_of_nonneg_left
        (radial_moment _ _ hp (m.mass t ht) (m.moment t ht)) (by positivity)
    _ = _ := by ring

/-- Uniform bound on the mean absolute replacement error. The factors
of four come from the four signs and the telescoping time sum. -/
theorem Window.replace :
    avg h.w (fun x => |m.weighted x - m.g (h.a x) * m.count x|) ≤
      16 * m.B * h.D * m.H := by
  have hB := m.bpos
  have hH := m.hpos
  have hD := h.density
  calc
    _ ≤ avg h.w (fun x => ∑ t ∈ range m.T, ∑ s, |m.err t s x|) := by
      apply avg_mono h.pos
      intro x _
      simp only [weighted, count, err, mul_sum, ← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ range m.T, ∑ s, avg h.w (fun x => |m.err t s x|) := by
      simp only [avg, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ t ∈ range m.T, ∑ _s : Sign,
        m.B * h.D * m.H * (radius m.T t / ((t:ℝ)+1)) :=
      sum_le_sum fun t ht => sum_le_sum fun s _ => m.one_sign t (mem_range.mp ht) s
    _ = (4 * m.B * h.D * m.H) * ∑ t ∈ range m.T, radius m.T t / ((t:ℝ)+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      simp only [sum_const, card_univ, Sign, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ (4 * m.B * h.D * m.H) * 4 :=
      mul_le_mul_of_nonneg_left (radial_sum m.T m.time) (by positivity)
    _ = _ := by ring

#print axioms Window.one_sign
#print axioms Window.replace
end Meeting
