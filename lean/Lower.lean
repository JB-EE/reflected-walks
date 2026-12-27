import Spectral
noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Four Meeting.Torus
variable {n : ℕ}
open Meeting.Three
variable (hn : 0 < n)

open Folding
theorem top_vector (hn : 0 < n) {r : ℝ} (hr : IsRadius (Q (n := n)) r) :
    ∃ v : GridLive n → ℝ, (∀ x, 0 ≤ v x) ∧ (∃ x, v x ≠ 0) ∧
      ∀ x, act gridQ v x = r * v x := by
  obtain ⟨s,hs,_,_,w,hw,hw1,he⟩ := perron hn (stationary_mean_pos hn)
  have hrs := hr.unique hs q0
  subst s
  have hrp := radius_pos hn hr
  have hne : ∃ x, w x ≠ 0 := by
    by_contra hh
    push_neg at hh
    simp [hh] at hw1
  obtain ⟨x,hx⟩ := hne
  have hlive : ¬ touch x := by
    intro h
    have h₁ := he x
    simp only [act, Q, if_pos h, zero_mul, sum_const_zero] at h₁
    exact mul_ne_zero hrp.ne' hx h₁.symm
  let p := index x hlive
  have hp : 0 < avg (fiber p) w := by
    refine sum_pos' (fun i _ => mul_nonneg (fiber_nonneg p i) (hw i))
      ⟨x, mem_univ _, ?_⟩
    rw [fiber_eq, if_pos (show viewPair x = p.val from rfl), one_mul]
    exact lt_of_le_of_ne (hw x) hx.symm
  refine ⟨push w,?_,⟨p,(div_pos hp (mass_pos hn p)).ne'⟩,push_eigen hn he⟩
  intro z
  exact div_nonneg (sum_nonneg fun y _ => mul_nonneg (fiber_nonneg z y) (hw y))
    (mass_pos hn _).le

theorem row_lower (hn : 0 < n) (v : GridLive n → ℝ)
    (hp : ∀ x, 0 ≤ v x) (he : ∀ x, act gridQ v x = root n * v x) (p : GridLive n)
    (h : 0 < v p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, C ≤ iter gridQ (fun _ => 1) t p / (root n)^t := by
  let D := ∑ x, v x
  have hd (x : GridLive n) : v x ≤ D := single_le_sum (fun i _ => hp i) (mem_univ x)
  have h0 := h.trans_le (hd p)
  have hr := (root_spec hn).2.2.1
  have hb (t : ℕ) (x : GridLive n) :
      (root n)^t * v x ≤ D * iter gridQ (fun _ => 1) t x := by
    induction t generalizing x with
    | zero => simpa only [pow_zero,one_mul,iter,mul_one] using hd x
    | succ t ih =>
      rw [pow_succ,mul_assoc,← he,iter,act,act,mul_sum,mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [mul_left_comm _ (gridQ x z),mul_left_comm D]
      exact mul_le_mul_of_nonneg_left (ih z) (gridQ_nonneg _ _)
  refine ⟨v p / D, by positivity, fun t => (div_le_div_iff₀ h0 (by positivity)).mpr ?_⟩
  linarith only [hb t p]

#print axioms top_vector
#print axioms row_lower
end Meeting.Six
