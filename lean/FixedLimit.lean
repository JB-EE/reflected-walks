import Spectral

/-!
# Survival along a fixed parity class

The symmetric lifted kernel divided by its radius is a contraction.
The squared norm of each normalized orbit decreases to a limit.
Polarization gives the corresponding limits of mixed products, and
symmetry turns those products into entries of even powers.
-/

noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Torus Meeting.Four Meeting.Three
open Rayleigh Filter Topology
variable {n : ℕ}

private theorem fixed_form (hn : 0 < n) (f : State n → ℝ) :
    |form Q f| ≤ root n * normSq f := by
  obtain ⟨r,hr,hm,_⟩ := perron_pair Q q0 qs (corner hn)
  have he := hr.unique (root_spec hn).2.1 q0
  subst r
  have h : |form Q f| ≤ form Q (fun i => |f i|) := by
    unfold form act
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (q0 i j)]
  simpa only [normSq, sq_abs] using h.trans (hm _)

private theorem fixed_bilinear (hn : 0 < n) (f g : State n → ℝ) :
    2 * avg g (act Q f) ≤ root n * (normSq f + normSq g) := by
  have ha := (abs_le.mp (fixed_form hn (fun i => f i + g i))).2
  have hb := (abs_le.mp (fixed_form hn (fun i => f i - g i))).1
  have he : form Q (fun i => f i + g i) - form Q (fun i => f i - g i) =
      2 * (avg f (act Q g) + avg g (act Q f)) := by
    rw [form, form, avg, avg, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [act, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    ring
  have hs : avg f (act Q g) = avg g (act Q f) := Q_swap f g
  rw [hs] at he
  have hq : normSq (fun i => f i + g i) + normSq (fun i => f i - g i) =
      2 * (normSq f + normSq g) := by
    unfold normSq
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  linarith only [ha, hb, he, congrArg (root n * ·) hq]

/-- The operator bound on the full pair space, with zero rows at contacts. -/
theorem fixed_contraction (hn : 0 < n) (f : State n → ℝ) :
    normSq (act Q f) ≤ root n ^ 2 * normSq f := by
  have hr := (root_spec hn).2.2.1
  have h := fixed_bilinear hn f (fun i => act Q f i / root n)
  have he : avg (fun i => act Q f i / root n) (act Q f) =
      normSq (act Q f) / root n := by
    simp only [avg, normSq, sq, div_mul_eq_mul_div, ← sum_div]
  rw [he, normSq_scale] at h
  have h' := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_left_comm (root n) 2, mul_div_cancel₀ _ hr.ne', ← mul_assoc (root n) (root n),
    ← sq, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')] at h'
  linarith only [h']

private theorem fixed_norm_limit (hn : 0 < n) (f : State n → ℝ) :
    ∃ c : ℝ, Tendsto (fun k : ℕ => normSq (iter Q f k) / root n ^ (2*k)) atTop (𝓝 c) := by
  have hr := (root_spec hn).2.2.1
  refine ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le ?_) ?_⟩
  · intro k
    rw [iter, Nat.mul_succ, pow_add, mul_comm (root n ^ (2*k)), ← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_iff₀ (by positivity)).mpr ((fixed_contraction hn _).trans_eq (mul_comm _ _)))
      (by positivity)
  · refine ⟨0, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private theorem fixed_swap (f g : State n → ℝ) (k : ℕ) :
    avg (iter Q f k) g = avg f (iter Q g k) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [itnext g, iter, ← ih, avg, avg, Q_swap]
    exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem fixed_polarize (f g : State n → ℝ) (k : ℕ) :
    normSq (iter Q (fun i => f i + g i) k) - normSq (iter Q f k) - normSq (iter Q g k) =
      2 * avg f (iter Q g (2*k)) := by
  rw [two_mul k, itadd, ← fixed_swap]
  unfold normSq avg
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [kernel_apply, kernel_apply Q f, kernel_apply Q g]
  simp only [mul_add, sum_add_distrib]
  ring

/-- Even powers have normalized limits against any pair of real tests. -/
theorem fixed_even (hn : 0 < n) (f g : State n → ℝ) :
    ∃ c : ℝ, Tendsto (fun k : ℕ => avg f (iter Q g (2*k)) / root n ^ (2*k)) atTop (𝓝 c) := by
  obtain ⟨a,ha⟩ := fixed_norm_limit hn (fun i => f i + g i)
  obtain ⟨b,hb⟩ := fixed_norm_limit hn f
  obtain ⟨d,hd⟩ := fixed_norm_limit hn g
  refine ⟨(a-b-d)/2, (((ha.sub hb).sub hd).div_const 2).congr fun k => ?_⟩
  rw [← sub_div, ← sub_div, fixed_polarize]
  ring

/-- At each fixed positive grid size and each starting state, survival
divided by the Perron power converges along every fixed parity offset. -/
theorem fixed_limit (hn : 0 < n) (x : State n) (l : ℕ) :
    ∃ c : ℝ, Tendsto (fun k : ℕ =>
      survival (pointLaw hn x) (2*k+l) / root n ^ (2*k+l)) atTop (𝓝 c) := by
  let f := fun y : State n => if y = x then (1:ℝ) else 0
  obtain ⟨c,hc⟩ := fixed_even hn f (iter Q live l)
  refine ⟨c / root n ^ l, (hc.div_const (root n ^ l)).congr fun k => ?_⟩
  rw [survival_iter, itadd _ (2*k) l, pow_add, div_div]
  simp only [avg, f, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  rfl

#print axioms fixed_contraction
#print axioms fixed_even
#print axioms fixed_limit
end Meeting.Six
