import Scale
import Radius
import VarGrid
noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Four Meeting.Torus
variable {n : ℕ}
open Meeting.Three
variable (hn : 0 < n)
open Real Filter Meeting.Seven

/-- Spectral radius of the original reflected live chain for every n>0. -/
def root (n : ℕ) : ℝ := if hn : 0 < n then Classical.choose (grid_perron hn) else 0
def normalizedD (n : ℕ) := 1 / ((n:ℝ)^2 * (1-root n))

theorem root_spec (hn : 0 < n) :
    IsRadius (gridQ (n := n)) (root n) ∧ IsRadius (Q (n := n)) (root n) ∧
      0 < root n ∧ root n < 1 ∧ 1 - 1 / M hn ≤ root n := by
  rw [root,dif_pos hn]
  exact Classical.choose_spec (grid_perron hn)

theorem root_finite (hn : 0 < n) (hm : 2 ≤ M hn) {k t : ℕ} (ht : (k+1)*b n ≤ t)
    (hsmall : (t:ℝ) ≤ M hn/2) :
    |normalizedD n - stationaryMean n| ≤ 4000 * (5*((1:ℝ)/2)^k + 100*V n/M hn) := by
  obtain ⟨r,hr,_,_,w,hp,hw,he⟩ := perron hn (stationary_mean_pos hn)
  have h := root_spec hn
  have hu := hr.unique h.2.1 q0
  subst r
  have a := eig_approx hn (stationary_mean_pos hn) h.2.2.1 h.2.2.2.1 hp hw he ht
    (mode_lower hm h.2.2.2.2 hsmall)
  rw [normalizedD, ← m_div hn,m_actual hn,mul_comm ((n:ℝ)^2),← div_div]
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2)]
  apply (div_le_iff₀ (by positivity)).mpr
  apply a.trans
  conv_lhs => rhs; rhs; unfold V
  exact le_of_eq (by ring)

theorem radius_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |normalizedD n - stationaryMean n| ≤ C / Real.log n := by
  obtain ⟨K,hK,h⟩ := block_rate (by norm_num : (0:ℝ) < 1/10)
  refine ⟨4000 * (5*K + 100*10000),by positivity,?_⟩
  filter_upwards [h,scale,small_V,eventually_gt_atTop 1] with n h1 h2 h3 hn
  have hn0 : 0 < n := by omega
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hn1
  have hm : 2 ≤ M hn0 := by
    rw [← m_actual hn0]
    exact le_trans (by unfold V; nlinarith only [hn1]) h2.1
  obtain ⟨k,hk,hk'⟩ := h1
  let t := clock (1/10) n
  have ht : (k+1)*b n ≤ t := by
    rw [mul_comm,b]
    unfold t clock
    omega
  have hsmall : (t:ℝ) ≤ M hn0 / 2 := by
    rw [← m_actual hn0]
    refine (Nat.floor_le (show 0 ≤ 1/10 * (n:ℝ)^2 * Real.log n / π by positivity)).trans ?_
    rw [div_le_iff₀ Real.pi_pos]
    linarith only [h2.2.2.2,mul_le_mul_of_nonneg_left Real.two_le_pi h3.1.le]
  refine (root_finite hn0 hm ht hsmall).trans ?_
  rw [← m_actual hn0, mul_div_assoc 100]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hk'
    (by norm_num : (0:ℝ) ≤ 5)) (mul_le_mul_of_nonneg_left h3.2 (by norm_num : (0:ℝ) ≤ 100)))
    (by norm_num : (0:ℝ) ≤ 4000)).trans_eq (by ring)

#print axioms root_spec
#print axioms root_finite
#print axioms radius_comparison
end Meeting.Six
