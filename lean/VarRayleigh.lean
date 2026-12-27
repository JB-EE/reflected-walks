import VarQ

/-!
# Perron eigenpair by maximization of a real quadratic form

For a finite nonnegative symmetric kernel, taking pointwise absolute values
preserves the squared norm and increases the quadratic form. Testing the
maximizer against scalar multiples of itself plus a coordinate vector gives
the eigenvector equation without differentiating. The radius bound is
stated for subsolutions, and hence also holds for complex eigenvectors.
-/

noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset

variable {X : Type} [Fintype X]

/-- A real eigenvalue with the upper bound for all nonnegative subsolutions. -/
structure IsRadius (P : X → X → ℝ) (r : ℝ) : Prop where
  eigen : ∃ f : X → ℝ, (∃ x, f x ≠ 0) ∧ ∀ x, act P f x = r * f x
  bound : ∀ (a : ℝ) (f : X → ℝ), (∀ x, 0 ≤ f x) → (∃ x, f x ≠ 0) →
    (∀ x, a * f x ≤ act P f x) → a ≤ r

theorem IsRadius.complex_le {P : X → X → ℝ} {r : ℝ} (h : IsRadius P r)
    (hp : ∀ x y, 0 ≤ P x y) (z : ℂ) (f : X → ℂ) (hne : ∃ x, f x ≠ 0)
    (he : ∀ x, ∑ y, (P x y : ℂ) * f y = z * f x) : ‖z‖ ≤ r := by
  obtain ⟨x,hx⟩ := hne
  refine h.bound _ (fun i => ‖f i‖) (fun _ => norm_nonneg _) ⟨x, norm_ne_zero_iff.mpr hx⟩ ?_
  intro i
  rw [← norm_mul, ← he, act]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i j)]

theorem IsRadius.real_le {P : X → X → ℝ} {r : ℝ} (h : IsRadius P r)
    (hp : ∀ x y, 0 ≤ P x y) (z : ℝ) (f : X → ℝ) (hne : ∃ x, f x ≠ 0)
    (he : ∀ x, act P f x = z * f x) : |z| ≤ r := by
  obtain ⟨x,hx⟩ := hne
  refine h.bound _ (fun i => |f i|) (fun _ => abs_nonneg _) ⟨x, abs_ne_zero.mpr hx⟩ ?_
  intro i
  rw [← abs_mul, ← he, act, act]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp i j)]

namespace Rayleigh

def normSq (f : X → ℝ) := ∑ i, (f i)^2

def form (P : X → X → ℝ) (f : X → ℝ) := ∑ i, f i * act P f i

theorem sphere_compact (X : Type) [Fintype X] :
    IsCompact {f : X → ℝ | normSq f = 1} := by
  have hc : Continuous (normSq (X := X)) :=
    continuous_finset_sum univ (fun i _ => (continuous_apply i).pow 2)
  have hb : IsCompact (Set.univ.pi fun _ : X => Set.Icc (-1:ℝ) 1) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hb.of_isClosed_subset (isClosed_eq hc continuous_const) ?_
  intro f hf i _
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp
    ((single_le_sum (s := univ) (fun j _ => sq_nonneg (f j)) (mem_univ i)).trans_eq hf))

theorem form_continuous (P : X → X → ℝ) : Continuous (form P) := by
  unfold form act
  exact continuous_finset_sum univ fun i _ => (continuous_apply i).mul
    (continuous_finset_sum univ fun j _ => continuous_const.mul (continuous_apply j))

theorem normSq_pos {f : X → ℝ} (hf : ∃ x, f x ≠ 0) : 0 < normSq f := by
  obtain ⟨i,hi⟩ := hf
  exact sum_pos' (fun j _ => sq_nonneg (f j))
    ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩

theorem abs_form (P : X → X → ℝ) (hp : ∀ i j, 0 ≤ P i j) (f : X → ℝ) :
    form P f ≤ form P (fun i => |f i|) := by
  unfold form act
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j _ => (le_abs_self _).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hp i j)]

theorem form_scale (P : X → X → ℝ) (f : X → ℝ) (t : ℝ) :
    form P (fun i => f i / t) = form P f / t^2 := by
  unfold form act
  simp only [← mul_div_assoc, ← sum_div, div_mul_eq_mul_div, div_div, ← sq]

theorem normSq_scale (f : X → ℝ) (t : ℝ) :
    normSq (fun i => f i / t) = normSq f / t^2 := by
  simp only [normSq, div_pow, ← sum_div]

theorem maximum (P : X → X → ℝ) (hp : ∀ i j, 0 ≤ P i j) (i₀ : X) :
    ∃ v : X → ℝ, (∀ i, 0 ≤ v i) ∧ normSq v = 1 ∧
      ∀ g : X → ℝ, form P g ≤ form P v * normSq g := by
  classical
  have hne : {f : X → ℝ | normSq f = 1}.Nonempty := by
    refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
    change normSq _ = 1
    simp [normSq, ite_pow]
  obtain ⟨f, hf, hmax⟩ := (sphere_compact X).exists_isMaxOn hne
    (form_continuous P).continuousOn
  change normSq f = 1 at hf
  refine ⟨fun i => |f i|, fun _ => abs_nonneg _, ?_, ?_⟩
  · simpa only [normSq, sq_abs] using hf
  intro g
  by_cases hg : ∃ i, g i ≠ 0
  · have hn := normSq_pos hg
    have hunit : normSq (fun i => g i / Real.sqrt (normSq g)) = 1 := by
      rw [normSq_scale, Real.sq_sqrt hn.le, div_self hn.ne']
    have h : form P (fun i => g i / Real.sqrt (normSq g)) ≤ form P f := hmax hunit
    rw [form_scale, Real.sq_sqrt hn.le] at h
    exact (div_le_iff₀ hn).mp (h.trans (abs_form P hp f))
  · push_neg at hg
    simp [normSq, form, hg]

section
variable [DecidableEq X]

private def pert (f : X → ℝ) (t : ℝ) (i j : X) := t * f j + if j = i then 1 else 0

private theorem pert_act (P : X → X → ℝ) (f : X → ℝ) (t : ℝ) (i j : X) :
    act P (pert f t i) j = t * act P f j + P j i := by
  simp only [act, pert, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  rw [mul_sum]
  exact congrArg (· + P j i) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

private theorem pert_form (P : X → X → ℝ) (hs : ∀ i j, P i j = P j i)
    (f : X → ℝ) (t : ℝ) (i : X) :
    form P (pert f t i) = t^2 * form P f + 2 * t * act P f i + P i i := by
  have step (j : X) : pert f t i j * act P (pert f t i) j =
      t^2 * (f j * act P f j) + t * (P i j * f j) +
      (if j = i then t * act P f j + P j i else 0) := by
    rw [pert_act, pert, hs i j]
    split <;> ring
  unfold form
  simp only [step, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true]
  unfold act
  ring

private theorem pert_normSq (f : X → ℝ) (t : ℝ) (i : X) :
    normSq (pert f t i) = t^2 * normSq f + 2 * t * f i + 1 := by
  have step (j : X) : (pert f t i j)^2 =
      t^2 * (f j)^2 + (if j = i then 2 * t * f j + 1 else 0) := by
    rw [pert]
    split <;> ring
  unfold normSq
  simp only [step, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true]
  ring

end

theorem eigen (P : X → X → ℝ) (hs : ∀ i j, P i j = P j i)
    (v : X → ℝ) (hv : normSq v = 1)
    (hm : ∀ g, form P g ≤ form P v * normSq g) (i : X) :
    act P v i = form P v * v i := by
  classical
  have h (t : ℝ) : t * (2 * (act P v i - form P v * v i)) ≤ form P v - P i i := by
    have hh := hm (pert v t i)
    rw [pert_form P hs, pert_normSq, hv] at hh
    linarith only [hh]
  by_contra hne
  have hd : 2 * (act P v i - form P v * v i) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  have he := h ((form P v - P i i + 1) / (2 * (act P v i - form P v * v i)))
  rw [div_mul_cancel₀ _ hd] at he
  linarith

/-- A nonnegative eigenvector normalized by total mass, and the quadratic bound. -/
theorem perron_pair (P : X → X → ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i j, P i j = P j i) (i₀ : X) :
    ∃ r : ℝ, IsRadius P r ∧ (∀ g, form P g ≤ r * normSq g) ∧
      ∃ w : X → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, act P w i = r * w i) := by
  obtain ⟨v,hv,hunit,hm⟩ := maximum P hp i₀
  have he := eigen P hs v hunit hm
  have hn : ∃ i, v i ≠ 0 := by
    by_contra hh
    push_neg at hh
    simp [normSq, hh] at hunit
  refine ⟨form P v, ⟨⟨v, hn, he⟩, ?_⟩, hm, ?_⟩
  · intro a f hf hne h
    apply le_of_mul_le_mul_right _ (normSq_pos hne)
    refine le_trans ?_ (hm f)
    rw [normSq, mul_sum, form]
    refine sum_le_sum fun i _ => ?_
    rw [sq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i) (hf i)
  · obtain ⟨i, hi⟩ := hn
    have hvp : 0 < ∑ j, v j :=
      sum_pos' (fun j _ => hv j) ⟨i, mem_univ i, lt_of_le_of_ne (hv i) hi.symm⟩
    refine ⟨fun i => v i / ∑ j, v j, fun i => div_nonneg (hv i) hvp.le,
      by rw [← sum_div, div_self hvp.ne'], ?_⟩
    intro j
    simp only [act, ← mul_div_assoc, ← sum_div]
    exact congrArg (· / ∑ i, v i) (he j)
end Rayleigh

#print axioms IsRadius.complex_le
#print axioms IsRadius.real_le
#print axioms Rayleigh.maximum
#print axioms Rayleigh.eigen
#print axioms Rayleigh.perron_pair
end Meeting.Six
