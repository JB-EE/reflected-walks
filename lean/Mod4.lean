import Shell
import Concrete

/-!
# The four-image potential on the same-colour state space

For each fixed first point and each choice of signs, subtraction of its
signed image permutes the second torus. Restricting nonnegative sums to
the same-colour pairs costs at most two for probability norms. The
unsigned kernel on the full torus may be any extension from the even
subgroup.
-/

noncomputable section
namespace Meeting.Four
open Finset ReflectedWalks.Images ReflectedWalks.UniformHits Meeting.Torus
variable {n : ℕ}

/-- Unsigned distance agrees with the absolute value of the centred
representative of a torus difference. -/
theorem freq_sub (b a : Fin (2*n)) :
    freq (b-a) = ReflectedWalks.Images.dist n b.val a.val := by
  unfold freq ReflectedWalks.Images.dist ReflectedWalks.Images.fold
  by_cases h : a ≤ b
  · rw [Fin.sub_val_of_le h]
    omega
  · rw [Fin.sub_def]
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem signed_sub (G : ℕ → ℕ → ℝ) (s : Sign) (a b : Point n) :
    signedValue G s a b =
      G (freq (b-reflect s a).1) (freq (b-reflect s a).2) := by
  change _ = G (freq (b.1-(reflect s a).1)) (freq (b.2-(reflect s a).2))
  rw [freq_sub, freq_sub]
  obtain ⟨s,t⟩ := s
  cases s <;> cases t <;> rfl

theorem signed_sum_sq (hn : 0 < n) (G : ℕ → ℕ → ℝ) (s : Sign) (a : Point n) :
    ∑ b : Point n, (signedValue G s a b)^2 =
      ∑ b : Point n, (G (freq b.1) (freq b.2))^2 := by
  letI : NeZero (2*n) := ⟨by omega⟩
  refine Fintype.sum_equiv (Equiv.subRight (reflect s a)) _ _ (fun b => ?_)
  rw [signed_sub]
  rfl

private theorem full_row (hn : 0 < n) (G : ℕ → ℕ → ℝ) (a : Point n) :
    ∑ b : Point n, (W G a b)^2 ≤
      16 * ∑ b : Point n, (G (freq b.1) (freq b.2))^2 := by
  have pt (b : Point n) : (W G a b)^2 ≤ 4 * ∑ s, (signedValue G s a b)^2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Sign => (1:ℝ))
      (fun s => signedValue G s a b)
    norm_num [one_mul, sum_signedValue, Sign, Fintype.card_prod] at h
    exact h
  refine (sum_le_sum fun b _ => pt b).trans_eq ?_
  rw [← mul_sum, sum_comm]
  simp only [signed_sum_sq hn, sum_const, card_univ, nsmul_eq_mul,
    Sign, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem restrict_sq (G : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ x : State n, (W G x.val.1 x.val.2)^2 ≤
      ∑ a : Point n, ∑ b : Point n, (W G a b)^2 := by
  let f := fun x : Start n => (W G x.1 x.2)^2
  calc
    _ = ∑ x ∈ univ.image (fun x : State n => x.val), f x := by
      rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
    _ ≤ ∑ x : Start n, f x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := Fintype.sum_prod_type f

private theorem rescale (hn : 0 < n) :
    (1 / ((starts n).length:ℝ)) * (Fintype.card (Point n):ℝ) = 2 * unitMass n := by
  have card : Fintype.card (Point n) = sites n := by
    simp only [Point, Fintype.card_prod, Fintype.card_fin, sites, sq]
  have he : 2 * (starts n).length = (sites n)^2 := by
    rw [starts_size, sites, ← pow_mul]
  have hs : 0 < sites n := by unfold sites; positivity
  have hp : 0 < (starts n).length := by
    have : 0 < sites n ^ 2 := by positivity
    omega
  have e : 2 * ((starts n).length:ℝ) = (sites n:ℝ)^2 := by exact_mod_cast he
  rw [card, unitMass]
  field_simp
  linarith

/-- Uniform probability second moment of Section 3's W on Ω. The
factor 32 includes both the four signed images and the restriction to Ω. -/
theorem W_sq (hn : 0 < n) (G : ℕ → ℕ → ℝ) {M : ℝ}
    (h : unitMass n * ∑ a : Point n, (G (freq a.1) (freq a.2))^2 ≤ M) :
    ∑ x : State n, uniform x * (W G x.val.1 x.val.2)^2 ≤ 32*M := by
  let v := 1 / ((starts n).length:ℝ)
  let B := ∑ a : Point n, (G (freq a.1) (freq a.2))^2
  unfold uniform
  rw [← mul_sum]
  calc
    _ ≤ v * ∑ _a : Point n, 16*B :=
      mul_le_mul_of_nonneg_left ((restrict_sq G n).trans
        (sum_le_sum fun a _ => full_row hn G a)) (by unfold v; positivity)
    _ = 32 * (unitMass n * B) := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
      unfold v
      rw [rescale hn]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

#print axioms freq_sub
#print axioms signed_sub
#print axioms signed_sum_sq
#print axioms W_sq

end Meeting.Four
