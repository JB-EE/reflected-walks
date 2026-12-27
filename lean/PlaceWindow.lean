import PlaceGrid

/-!
# The first-contact estimate for folded Lipschitz tests

Only the observable and its modulus change in the restarted window.
The visit count still involves the three-image trace, whose second
moment is bounded in Section 4.
-/
noncomputable section
namespace Meeting.Place
open Finset ReflectedWalks.Images ReflectedWalks.UniformHits Meeting.Torus Meeting.Four
open scoped Real
variable {n : ℕ} [NeZero (2*n)] {f : ℝ → ℝ → ℝ}

def testWindow (q : Scenario n) (hf : Lip f) : Window q.law :=
  { window q with
    g := centeredTest f
    H := 4
    hpos := by norm_num
    modulus := by
      intro z
      change unitMass n * ∑ a : Point n,
        |centeredTest f (translate a z) - centeredTest f a| ≤ 4 * dispScale z
      apply unif_le (by have := q.size; omega)
      intro a
      rw [centeredTest, centeredTest, sub_sub_sub_cancel_right]
      exact eval_shift hf a z }

theorem testRepresentation (q : Scenario n) (hf : Lip f) :
    q.Representation (testWindow q hf) :=
  ⟨rfl, rfl, (representation q).factor, centeredTest_sum (by have := q.size; omega) f⟩

theorem mixed_moment (hn : 0 < n) (hf : Lip f) :
    unitMass n * ∑ a : Point n, ((centeredTest f a)^2 + (trace (green n) a)^2) ≤
      4 + 46096 := by
  rw [sum_add_distrib, mul_add]
  refine add_le_add (unif_le hn ?_) trace_second
  intro a
  have h := pow_le_pow_left₀ (abs_nonneg _) (centeredTest_abs hf a) 2
  rw [sq_abs] at h
  exact h.trans (by norm_num)

theorem window_count (q : Scenario n) (hf : Lip f) (x : State n) (hx : q.chain.w x ≠ 0) :
    |(testWindow q hf).count x - (green n 0 0 + trace (green n) (firstSite x))| ≤
      4 * (2 + 32 * (1 + (4:ℝ)⁻¹)) := by
  have meet (y : State n) (hy : q.law.w y ≠ 0) :
      project (q.law.a y) = project y.val.2 := of_decide_eq_true (q.chain.support y hy)
  have ha : (sites n:ℝ) * (32*unitMass n) ≤ 32 := by
    rw [mul_left_comm, scaling (by have := q.size; omega), mul_one]
  have tail : 32 * unitMass n / (1 - ratio n) ≤ 32 * (1 + (4:ℝ)⁻¹) :=
    tail_scale (by have := q.size; unfold sites; positivity)
      (by unfold unitMass; positivity) (by norm_num) ha
  exact ((twoStep q).trace meet x hx).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl tail) (by norm_num))

def cost (J C δ : ℝ) :=
  let D := 4*J + 4*(2+C)
  4*J*2 + 2*(((1+C)/2 + C*(1+δ⁻¹))*(8*2)) + 16*128*D*4 +
    D*(4+46096) + (4*(2+32*(1+(4:ℝ)⁻¹)))^2

theorem test_bound (q : Scenario n) (hf : Lip f) :
    |avg q.chain.w (fun x => eval f (firstSite x)) - grid n f| ≤
      cost q.K q.C q.δ / ((1/(2*π^2))*Real.log n) := by
  have hn : 0 < n := by have := q.size; omega
  have h : (1:ℝ) < n := by exact_mod_cast q.size
  exact (Scenario.model (testRepresentation q hf)).rate
    (eval f) (trace (green n)) (grid n f) (green n 0 0)
    (4*(2+32*(1+(4:ℝ)⁻¹))) (4+46096) 2 q.K (1/(2*π^2)) n
    (unif_le hn (fun a => centeredTest_abs hf a)) q.Kpos
    (Scenario.startBound (testRepresentation q hf)) (window_count q hf)
    (mixed_moment hn hf) (fun _ => rfl) h (by positivity) (trace_growth q.size)

def gridC := max (cost 0 576 4) (cost cornerConstant 576 4) / (1/(2*π^2))

theorem gridC_pos : 0 < gridC := by
  unfold gridC cost
  dsimp
  unfold cornerConstant
  positivity

omit [NeZero (2*n)] in
theorem place_grid (hn : 1 < n) (hf : Lip f) :
    |avg (stationaryLaw (show 0 < n by omega)).w (fun x => eval f (firstSite x)) - grid n f| ≤
      gridC / Real.log n ∧
    |avg (cornersLaw (show 0 < n by omega)).w (fun x => eval f (firstSite x)) - grid n f| ≤
      gridC / Real.log n := by
  letI : NeZero (2*n) := ⟨by omega⟩
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (1/(2*π^2))*Real.log n := mul_pos (by positivity) (Real.log_pos h)
  rw [gridC, div_div]
  exact ⟨(test_bound (fromUniform hn) hf).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) hp.le),
    (test_bound (fromCorners hn) hf).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)⟩

#print axioms testWindow
#print axioms testRepresentation
#print axioms mixed_moment
#print axioms window_count
#print axioms test_bound
#print axioms gridC_pos
#print axioms place_grid
end Meeting.Place
