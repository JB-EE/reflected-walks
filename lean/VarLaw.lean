import VarQ

/-!
# First-step equations for contact and its mean time

Read the arrival law from either end of the path. Its absolutely summable
time series gives one recursion for an arbitrary reward collected through
the first contact. Live and contact rewards give the two special cases.
-/

noncomputable section
namespace Meeting.Six
open Finset ReflectedWalks.Images Meeting.Torus Meeting.Four Meeting.Three

variable {n : ℕ} (hn : 0 < n)

/-- The same arrival construction as for the two distinguished laws, at any state. -/
def pointLaw (x : State n) :
    Occupation transition (fun y => if y = x then 1 else 0) touch :=
  occupation hn _ (fun _ => by split <;> norm_num) (by simp)

/-- The mean first meeting time, zero for initial contacts. -/
def e (x : State n) := mean (pointLaw hn x)

/-- Average of a test function of the first walker's position at first contact. -/
def J (f : Point n → ℝ) (x : State n) :=
  avg (pointLaw hn x).w (fun y => f (firstSite y))

theorem e_corners : e hn (corner hn) = mean (cornersLaw hn) := rfl

theorem e_cornerMean : e hn (corner hn) / (n:ℝ)^2 = cornerMean n := by
  rw [e_corners, cornerMean, dif_pos hn]

theorem J_corners (f : Point n → ℝ) :
    J hn f (corner hn) = avg (cornersLaw hn).w (fun y => f (firstSite y)) := rfl

theorem J_bound (f : Point n → ℝ) (hf : ∀ a, |f a| ≤ 1) (x : State n) :
    |J hn f x| ≤ 1 := by
  exact (abs_avg _ _ (pointLaw hn x).pos).trans
    ((avg_mono (pointLaw hn x).pos (g := fun _ => 1)
      (fun y _ => hf (firstSite y))).trans_eq (avg_const _ (pointLaw hn x).mass 1))

section
variable {p : State n → ℝ} (o : Occupation transition p touch)

theorem last_step (t : ℕ) (g : State n → ℝ) :
    avg (o.a (t+1)) g =
      avg (o.a t) (fun x => if touch x then 0 else ∑ y, transition x y * g y) := by
  simp only [avg, o.step, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  split <;> simp

end

theorem point_initial (x : State n) (g : State n → ℝ) :
    avg ((pointLaw hn x).a 0) g = g x := by
  rw [(pointLaw hn x).zero]
  simp [avg]

theorem backward (x : State n) (t : ℕ) (g : State n → ℝ) :
    avg ((pointLaw hn x).a (t+1)) g =
      if touch x then 0 else ∑ y, transition x y * avg ((pointLaw hn y).a t) g := by
  induction t generalizing g with
  | zero => simp only [last_step, point_initial]
  | succ t ih =>
    rw [last_step, ih]
    simp only [last_step _ t]

/-- Expected total of an observable paid at every arrival including contact. -/
def reward (g : State n → ℝ) (x : State n) :=
  ∑ y, (∑' t, (pointLaw hn x).a t y) * g y

theorem reward_sum (g : State n → ℝ) (x : State n) :
    HasSum (fun t => avg ((pointLaw hn x).a t) g) (reward hn g x) :=
  hasSum_sum (f := fun y t => (pointLaw hn x).a t y * g y)
    (fun y _ => ((pointLaw hn x).finite y).hasSum.mul_right (g y))

theorem reward_step (g : State n → ℝ) (x : State n) :
    reward hn g x =
      g x + if touch x then 0 else ∑ y, transition x y * reward hn g y := by
  have tail : HasSum (fun t => avg ((pointLaw hn x).a (t+1)) g)
      (if touch x then 0 else ∑ y, transition x y * reward hn g y) := by
    by_cases hx : touch x
    · simp only [backward, if_pos hx]
      exact hasSum_zero
    simp only [backward, if_neg hx]
    exact hasSum_sum (f := fun y t => transition x y * avg ((pointLaw hn y).a t) g)
      (fun y _ => (reward_sum hn g y).mul_left (transition x y))
  have h := (hasSum_nat_add_iff (f := fun t => avg ((pointLaw hn x).a t) g) 1).mp tail
  rw [sum_range_one, point_initial, add_comm] at h
  exact (reward_sum hn g x).unique h

theorem e_reward : e hn = reward hn (fun y => if touch y then 0 else 1) := by
  funext x
  unfold e mean reward
  exact sum_congr rfl fun y _ => by by_cases hy : touch y <;> simp [Occupation.v, hy]

theorem J_reward (f : Point n → ℝ) :
    J hn f = reward hn (fun y => if touch y then f (firstSite y) else 0) := by
  funext x
  unfold J avg reward
  exact sum_congr rfl fun y _ => by by_cases hy : touch y <;> simp [Occupation.w, hy]

theorem e_poisson (x : State n) :
    e hn x = if touch x then 0 else 1 + ∑ y, transition x y * e hn y := by
  rw [e_reward, reward_step]
  split <;> simp

theorem J_harmonic (f : Point n → ℝ) (x : State n) :
    J hn f x = if touch x then f (firstSite x) else ∑ y, transition x y * J hn f y := by
  rw [J_reward, reward_step]
  split <;> simp

section
variable {p : State n → ℝ} (o : Occupation transition p touch)

theorem J_average (f : Point n → ℝ) :
    avg p (J hn f) = avg o.w (fun y => f (firstSite y)) := by
  rw [← o.harmonic (J hn f) (fun x hx => by rw [J_harmonic hn f x, if_neg hx])]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : o.w x = 0
  · simp [hx]
  · rw [J_harmonic hn f x, if_pos (o.support _ hx)]

theorem e_average : avg p (e hn) = mean o := by
  have hit : avg o.w (e hn) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : o.w x = 0
    · simp [hx]
    · rw [e_poisson hn x, if_pos (o.support _ hx), mul_zero]
  have live : avg o.v (fun x => ReflectedWalks.Parity.act transition (e hn) x - e hn x) =
      -mean o := by
    rw [avg, mean, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : o.v x = 0
    · simp [hx]
    rw [e_poisson hn x, if_neg (o.live _ hx), ReflectedWalks.Parity.act]
    ring
  have h := stopped_balance o (e hn)
  rw [hit, live, zero_sub] at h
  exact neg_inj.mp h

end

theorem J_uniform (f : Point n → ℝ) :
    ∑ x, uniform x * J hn f x = avg (stationaryLaw hn).w (fun y => f (firstSite y)) :=
  J_average hn (stationaryLaw hn) f

theorem e_uniform : ∑ x, uniform x * e hn x = mean (stationaryLaw hn) :=
  e_average hn (stationaryLaw hn)

#print axioms e_corners
#print axioms e_cornerMean
#print axioms J_corners
#print axioms J_bound
#print axioms last_step
#print axioms point_initial
#print axioms backward
#print axioms reward_sum
#print axioms reward_step
#print axioms e_reward
#print axioms J_reward
#print axioms e_poisson
#print axioms J_harmonic
#print axioms J_average
#print axioms e_average
#print axioms J_uniform
#print axioms e_uniform

end Meeting.Six
