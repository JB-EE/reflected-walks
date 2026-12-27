import Window4

/-! The two starting laws and the explicit first-contact trace estimate.
Only the grid size is an input to the final result. -/
noncomputable section
namespace Meeting.Four
open ReflectedWalks.Images Meeting.Torus
open scoped Real

/-- A conservative constant. The factor multiplying 1/log n is independent of n. -/
def allowance (J C δ : ℝ) :=
  let F : ℝ := 1+46096
  let D := 4*J + 4*(2+C)
  4*J*F + 2*(((1+C)/2+C*(1+δ⁻¹))*(8*F)) +
    16*128*D*Real.sqrt shiftC + D*(2*46096) + (4*(32*(1+(4:ℝ)⁻¹)))^2

def boundC := (max (allowance 0 576 4) (allowance cornerConstant 576 4)) / (1/(2*π^2))

theorem boundC_pos : 0 < boundC := by
  unfold boundC allowance
  dsimp
  unfold cornerConstant
  positivity

variable {n : ℕ} [NeZero (2*n)]

def traceAverage (n : ℕ) [NeZero (2*n)] :=
  unitMass n * ∑ a : Point n, trace (green n) a

def firstAverage (w : State n → ℝ) := avg w (fun x => trace (green n) (firstSite x))

theorem first_bound (q : Scenario n) :
    |firstAverage q.chain.w - traceAverage n| ≤
      allowance q.K q.C q.δ / ((1/(2*π^2))*Real.log n) := by
  have ha : ((window q).T:ℝ) * (32*unitMass n) ≤ 32 := by
    change (sites n:ℝ) * (32*unitMass n) ≤ 32
    rw [mul_left_comm, scaling (by have := q.size; omega), mul_one]
  exact Scenario.trace_rate (representation q) (green n) (probability n) ((sites n:ℝ)/2)
    (32*unitMass n) 4 32 46096 (1/(2*π^2)) (twoStep q)
    (by unfold unitMass; positivity) (by norm_num) ha (fun _ => rfl) trace_second
    (by positivity) (trace_growth q.size)

/-- Section 5, Lemma 3 for both specified laws of the actual walk.
The Nonzero instance is implied by the stated size condition. -/
theorem first_meeting (hn : 1 < n) :
    |firstAverage (stationaryLaw (show 0 < n by omega)).w - traceAverage n| ≤
      boundC / Real.log n ∧
    |firstAverage (cornersLaw (show 0 < n by omega)).w - traceAverage n| ≤
      boundC / Real.log n := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (1/(2*π^2)) * Real.log n := mul_pos (by positivity) (Real.log_pos h)
  rw [boundC, div_div]
  constructor
  · exact (first_bound (fromUniform hn)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)
  · exact (first_bound (fromCorners hn)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)

/-- On the even subgroup, green is the paper's centered transition series. -/
theorem green_on_H (x : Point n) (hx : ReflectedWalks.UniformHits.parity x = 0) :
    HasSum (fun t => single (2*t) 0 x - 1/((sites n:ℝ)/2))
      (green n (freq x.1) (freq x.2)) := by
  have h := green_series (0 : Point n) x (by rw [hx]; rfl) (false,false)
  rw [signed_sub, show ReflectedWalks.UniformHits.reflect (false,false)
      (0 : Point n) = 0 from rfl, sub_zero] at h
  simpa only [show ∀ t : ℕ, single t x 0 = single t 0 x from fun t => single_symm t x 0] using h

/-- The L² estimate in shortest Euclidean distance, under uniform probability. -/
theorem translation_norm (z : Point n) :
    Real.sqrt (unitMass n * ∑ a : Point n,
      (trace (green n) (ReflectedWalks.UniformHits.translate a z) - trace (green n) a)^2)
      ≤ Real.sqrt shiftC * Real.sqrt (Real.sqrt (dispSq z) / ((2*n:ℕ):ℝ)) := by
  have hs : 0 ≤ shiftC := by unfold shiftC; exact mul_nonneg (by norm_num) phaseC_nonneg
  have eq : dispScale z = Real.sqrt (Real.sqrt (dispSq z) / ((2*n:ℕ):ℝ)) := by
    unfold dispScale
    rw [sites, Nat.cast_pow, Real.sqrt_div (by unfold dispSq; positivity),
      Real.sqrt_sq (by positivity)]
  rw [← eq, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt hs]
  exact trace_L2 z

#check green_on_H
#check translation_norm
#print axioms green_on_H
#print axioms translation_norm

#check trace_mean
#check trace_second
#check W_second
#check trace_L2
#check gaussian
#check pair_mixing
#check two_step_mix
#check green_series
#check stationary_density
#check corner_density
#check first_meeting
#print axioms boundC_pos
#print axioms first_bound
#print axioms first_meeting

end Meeting.Four
