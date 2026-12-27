import Mixing
import Mod4Gaussian

/-!
# Uniform and opposite-corner starts

This instantiates the Section 5 scenario parameters for the actual torus
walk. The arguments are the arrival records, including their finite-mean
condition. The transition, mixing, parity, and early entry bounds are proved.
-/
noncomputable section
namespace Meeting.Torus
open ReflectedWalks.Images ReflectedWalks.UniformHits ReflectedWalks.Parity
open Real
variable {n : ℕ}

def corner (hn : 0 < n) : State n :=
  ⟨(origin hn, antipode hn), by
    rw [starts_mem, sameColor, decide_eq_true_eq]
    simp only [origin, antipode]
    omega⟩

theorem corner_separation (hn : 0 < n) (i : Sign) (a : Point n) :
    (sites n:ℝ)/4 ≤ Four.dispSq (a - origin hn) +
      Four.dispSq (reflect i a - antipode hn) := by
  have eq (u : Fin (2*n)) (b : Bool) :
      (ReflectedWalks.Images.dist n u.val 0:ℝ) +
      (ReflectedWalks.Images.dist n (if b then flip n u.val else u.val) n:ℝ) = n := by
    exact_mod_cast (show ReflectedWalks.Images.dist n u.val 0 +
      ReflectedWalks.Images.dist n (if b then flip n u.val else u.val) n = n by
      unfold ReflectedWalks.Images.dist fold ReflectedWalks.Images.flip
      repeat' split
      all_goals omega)
  have axis₁ : (Four.freq (a.1-(origin hn).1):ℝ) +
      (Four.freq ((reflect i a).1-(antipode hn).1):ℝ) = n := by
    rw [Four.freq_sub, Four.freq_sub]
    obtain ⟨p,q⟩ := i
    cases p
    · exact eq a.1 false
    · exact eq a.1 true
  have axis₂ : (Four.freq (a.2-(origin hn).2):ℝ) +
      (Four.freq ((reflect i a).2-(antipode hn).2):ℝ) = n := by
    rw [Four.freq_sub, Four.freq_sub]
    obtain ⟨p,q⟩ := i
    cases q
    · exact eq a.2 false
    · exact eq a.2 true
  have sq (u v : ℝ) (h : u+v = n) : (n:ℝ)^2/2 ≤ u^2+v^2 := by
    rw [← h]
    nlinarith [sq_nonneg (u-v)]
  simp only [Four.dispSq, Prod.fst_sub, Prod.snd_sub, sites, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat]
  linarith only [sq _ _ axis₁, sq _ _ axis₂]

def cornerConstant : ℝ := 2*(2048*32)^2

private theorem scale_corner {s T A B : ℝ} (hs : 0 < s) (hT : 0 < T)
    (h : T/4 ≤ A+B) :
    (2048/s * exp (-(A/(8*s)))) * (2048/s * exp (-(B/(8*s)))) ≤
      cornerConstant * (1/T)^2 := by
  have he : T/(32*s) ≤ A/(8*s) + B/(8*s) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h hs.le]
  rw [mul_mul_mul_comm, ← exp_add, ← neg_add]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg he)) (by positivity)).trans ?_
  have ha : 0 < T/(32*s) := by positivity
  have hq : (T/(32*s))^2/2 ≤ exp (T/(32*s)) := by
    linarith [quadratic_le_exp_of_nonneg ha.le]
  rw [exp_neg]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hq) (by positivity)).trans ?_
  exact le_of_eq (by unfold cornerConstant; field_simp; ring)

theorem corner_entry (hn : 0 < n) (t : ℕ) (ht : t ≤ 4*sites n) (i : Sign) (a : Point n) :
    |kernel transition t (corner hn) (graph i a)| ≤ cornerConstant * (unitMass n)^2 := by
  rw [kernel_product, abs_mul]
  exact (mul_le_mul (Four.gaussian hn t ht (origin hn) a)
    (Four.gaussian hn t ht (antipode hn) (reflect i a)) (abs_nonneg _) (by positivity)).trans
    (scale_corner (by positivity) (sites_pos hn) (corner_separation hn i a))

theorem transition_row (x : State n) : ∑ y, transition x y = 1 := by
  have h := act_step x (fun _ => 1)
  simp only [act, mul_one] at h
  rw [h]
  norm_num [pairs, dirs]

theorem transition_symm (x y : State n) : transition x y = transition y x := by
  have he (z w : State n) : kernel transition 1 z w = transition z w := by
    simp [kernel, iter, act]
  rw [← he x y, ← he y x, kernel_product, kernel_product,
    Four.single_symm _ x.val.1 y.val.1, Four.single_symm _ x.val.2 y.val.2]

theorem uniform_invariant : Invariant transition (uniform (n := n)) := by
  intro y
  simp only [uniform, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x _ => transition_symm x y), transition_row, mul_one]

def uniformScenario (hn : 1 < n) (o : Occupation (transition (n := n)) uniform touch) :
    Scenario n where
  size := hn
  start := uniform
  base := o
  chain := o
  χ := checker
  C := 576
  δ := 4
  K := 0
  positive := by norm_num
  Kpos := le_rfl
  mix := pair_mixing (by omega)
  kind := Or.inl ⟨rfl, uniform_invariant⟩

def cornerScenario (hn : 1 < n) (o : Occupation (transition (n := n)) uniform touch)
    (c : Occupation transition (fun y => if y = corner (show 0 < n by omega) then 1 else 0) touch) :
    Scenario n where
  size := hn
  start := fun y => if y = corner (show 0 < n by omega) then 1 else 0
  base := o
  chain := c
  χ := checker
  C := 576
  δ := 4
  K := cornerConstant
  positive := by norm_num
  Kpos := by unfold cornerConstant; positivity
  mix := pair_mixing (by omega)
  kind := Or.inr ⟨corner (by omega), rfl, fun t ht => corner_entry (by omega) t (by omega)⟩

#print axioms corner_separation
#print axioms corner_entry
#print axioms uniform_invariant
#print axioms uniformScenario
#print axioms cornerScenario
end Meeting.Torus
