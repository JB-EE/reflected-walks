import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite first-hit distributions and occupation balance

All weights are real. The proof uses the marginal in the first coordinate,
so the estimates never require independence of the walkers at contact.
-/

noncomputable section
namespace Meeting
open Finset
variable {X A : Type} [Fintype X] [Fintype A]

def avg (w f : X → ℝ) : ℝ := ∑ x, w x * f x

theorem avg_sub (w f g : X → ℝ) :
    avg w (fun x => f x - g x) = avg w f - avg w g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem abs_avg (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    |avg w f| ≤ avg w (fun x => |f x|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun x _ => by rw [abs_mul, abs_of_nonneg (hw x)]

theorem avg_mono {w f g : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, w x ≠ 0 → f x ≤ g x) : avg w f ≤ avg w g := by
  refine sum_le_sum fun x _ => ?_
  by_cases he : w x = 0
  · simp [he]
  · exact mul_le_mul_of_nonneg_left (h x he) (hw x)

theorem avg_const (w : X → ℝ) (hw : ∑ x, w x = 1) (c : ℝ) :
    avg w (fun _ => c) = c := by rw [avg, ← sum_mul, hw, one_mul]

theorem avg_error {w f g : X → ℝ} {e : ℝ}
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (h : ∀ x, w x ≠ 0 → |f x - g x| ≤ e) :
    |avg w f - avg w g| ≤ e := by
  rw [← avg_sub]
  exact (abs_avg _ _ hw).trans ((avg_mono hw (g := fun _ => e) h).trans_eq
    (avg_const w mass e))

def marginal [DecidableEq A] (w : X → ℝ) (a : X → A) (u : A) :=
  ∑ x, if a x = u then w x else 0

theorem marginal_avg [DecidableEq A] (w : X → ℝ) (a : X → A) (f : A → ℝ) :
    avg w (fun x => f (a x)) = avg (marginal w a) f := by
  unfold avg marginal
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset A))]
  simp

/-- u is the mass of a single site under the reference uniform law. -/
structure Hit (X A : Type) [Fintype X] [Fintype A] [DecidableEq A] where
  w : X → ℝ
  a : X → A
  u : ℝ
  D : ℝ
  pos : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1
  unif : 0 ≤ u
  density : 0 ≤ D
  bound : ∀ z, marginal w a z ≤ D * u

variable [DecidableEq A]

theorem Hit.dominate (h : Hit X A) (f : A → ℝ) (hf : ∀ z, 0 ≤ f z) :
    avg h.w (fun x => f (h.a x)) ≤ h.D * (h.u * ∑ z, f z) := by
  rw [marginal_avg, avg, ← mul_assoc, mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (h.bound z) (hf z)

/-- Combine early visits with the density comparison at the mixing time. -/
theorem corner_density (T : ℕ) (u C B early late stationary : ℝ)
    (visits : ℕ → Bool × Bool → ℝ)
    (tu : (T : ℝ) * u = 1) (hb : 0 ≤ B)
    (hs : stationary ≤ 4 * u) (hl : late ≤ B * stationary)
    (he : early ≤ ∑ t ∈ range T, ∑ s, visits t s)
    (hv : ∀ t < T, ∀ s, visits t s ≤ C * u^2) :
    early + late ≤ (4*C + 4*B)*u := by
  have h : early ≤ ∑ _t ∈ range T, ∑ _s : Bool × Bool, C * u^2 :=
    he.trans (sum_le_sum fun t ht => sum_le_sum fun s _ => hv t (mem_range.mp ht) s)
  have e : early ≤ 4*C*u := by
    refine h.trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
      card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 4*C*u*((T:ℝ)*u) := by ring
      _ = _ := by rw [tu, mul_one]
  have l := hl.trans (mul_le_mul_of_nonneg_left hs hb)
  linarith

/-- For a first-hit law w, v counts expected visits strictly before contact. -/
def Balance (P : X → X → ℝ) (start w v : X → ℝ) : Prop :=
  ∀ y, w y + v y = start y + ∑ x, v x * P x y

theorem optional (P : X → X → ℝ) (start w v U : X → ℝ)
    (flow : Balance P start w v)
    (harmonic : ∀ x, v x ≠ 0 → ∑ y, P x y * U y = U x) :
    avg w U = avg start U := by
  have h : (∑ y, (w y + v y) * U y) =
      ∑ y, (start y + ∑ x, v x * P x y) * U y := by
    exact sum_congr rfl (fun y _ => by rw [flow y])
  simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc] at h
  have hv : (∑ y, ∑ x, v x * (P x y * U y)) = ∑ x, v x * U x := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    by_cases hx : v x = 0
    · simp [hx]
    · rw [harmonic x hx]
  rw [hv] at h
  exact add_right_cancel h

#print axioms marginal_avg
#print axioms Hit.dominate
#print axioms corner_density
#print axioms optional
end Meeting
