import Alt3

/-! A finite calculation on two integer lattices. Rotation through π/4 and
dilation by √2 give exact equalities for the even sublattice. The two
resulting signed sums can be truncated to the same square at a cost O(1/M).
-/

noncomputable section
namespace Meeting.Three
open Finset

private def diamond (M : ℕ) : Finset (ℤ × ℤ) :=
  (box M).filter fun p => p.1.natAbs + p.2.natAbs ≤ M

private theorem in_box (M : ℕ) (x y : ℤ) :
    (x,y) ∈ box M ↔ x.natAbs ≤ M ∧ y.natAbs ≤ M := by
  simp only [box, mem_product, mem_Icc]
  omega

private theorem in_diamond (M : ℕ) (x y : ℤ) :
    (x,y) ∈ diamond M ↔ x.natAbs + y.natAbs ≤ M := by
  rw [diamond, mem_filter, in_box]
  dsimp only
  omega

private theorem even_weight (p : ℤ × ℤ) :
    ch p * w p + w p = if (p.1+p.2)%2 = 0 then 2 * w p else 0 := by
  unfold ch signZ
  split_ifs <;> first | omega | ring

private theorem rotated_weight (x y : ℤ) : w (x,y) = 2 * w (x+y,x-y) := by
  simp only [w, Int.cast_add, Int.cast_sub]
  rw [show ((x:ℝ)+y)^2 + ((x:ℝ)-y)^2 = ((x:ℝ)^2+y^2)*2 by ring,
    div_mul_eq_div_div, mul_div_cancel₀ _ two_ne_zero]

private theorem rotate (U V : Finset (ℤ × ℤ))
    (h : ∀ x y : ℤ, (x,y) ∈ U ↔ (x+y,x-y) ∈ V) :
    (∑ p ∈ V, ch p * w p) + ∑ p ∈ V, w p = ∑ p ∈ U, w p := by
  rw [← sum_add_distrib]
  simp_rw [even_weight]
  rw [← sum_filter]
  symm
  refine sum_bij (fun p _ => (p.1+p.2,p.1-p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    exact mem_filter.mpr ⟨(h x y).mp hp, by dsimp only; omega⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨x,y⟩ hp
    obtain ⟨hv, he⟩ := mem_filter.mp hp
    dsimp only at he
    have inv : ((x+y)/2+(x-y)/2, (x+y)/2-(x-y)/2) = (x,y) := by
      rw [Prod.mk.injEq]
      omega
    exact ⟨((x+y)/2,(x-y)/2), (h _ _).mpr (inv.symm ▸ hv), inv⟩
  · exact fun p _ => rotated_weight p.1 p.2

private theorem rotate_twice (M : ℕ) :
    A (2*M) + (∑ p ∈ diamond (2*M), ch p * w p) = S M - S (2*M) := by
  have h₁ := rotate (diamond (2*M)) (box (2*M)) (by
    intro x y
    rw [in_diamond, in_box]
    omega)
  have h₂ := rotate (box M) (diamond (2*M)) (by
    intro x y
    rw [in_box, in_diamond]
    omega)
  unfold A S
  linarith only [h₁, h₂]

private theorem abs_sq_cast (x : ℤ) : (x.natAbs:ℝ)^2 = (x:ℝ)^2 := by
  rw [Int.cast_natAbs, Int.cast_abs, sq_abs]

private theorem far_den (M : ℕ) (x y : ℤ) (h : M ≤ x.natAbs ∨ M ≤ y.natAbs) :
    (M:ℝ)^2 ≤ (x:ℝ)^2 + (y:ℝ)^2 := by
  rw [← abs_sq_cast x, ← abs_sq_cast y]
  rcases h with h|h
  · exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2).trans
      (le_add_of_nonneg_left (sq_nonneg _))

private theorem w_anti_row {M : ℕ} (hm : 0 < M) (x y z : ℤ)
    (h : M ≤ x.natAbs ∨ M ≤ y.natAbs) (h' : y.natAbs ≤ z.natAbs) :
    w (x,z) ≤ w (x,y) := by
  apply one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) (far_den M x y h))
  dsimp only
  rw [← abs_sq_cast y, ← abs_sq_cast z]
  exact add_le_add_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h') _) _

private def slices (l u : ℕ) : Finset ℤ :=
  Icc (-(u:ℤ)) (-max 1 (l:ℤ)) ∪ Icc (l:ℤ) (u:ℤ)

private theorem in_slices (l u : ℕ) (y : ℤ) :
    y ∈ slices l u ↔ l ≤ y.natAbs ∧ y.natAbs ≤ u := by
  simp only [slices, mem_union, mem_Icc]
  omega

private theorem slices_bound (M : ℕ) (hm : 0 < M) (x : ℤ) (l u : ℕ)
    (far : M ≤ x.natAbs ∨ M ≤ l) :
    |∑ y ∈ slices l u, ch (x,y) * w (x,y)| ≤ 2 / (M:ℝ)^2 := by
  have hd : Disjoint (Icc (-(u:ℤ)) (-max 1 (l:ℤ))) (Icc (l:ℤ) (u:ℤ)) := by
    simp only [disjoint_left, mem_Icc]
    omega
  have hb (y : ℤ) (hy : l ≤ y.natAbs) : w (x,y) ≤ 1/(M:ℝ)^2 :=
    one_div_le_one_div_of_le (by positivity) (far_den M x y (by omega))
  simp only [ch, mul_assoc, ← mul_sum, abs_mul, signZ_abs, one_mul]
  rw [slices, sum_union hd]
  refine (abs_add_le _ _).trans ?_
  rw [show 2 / (M:ℝ)^2 = 1/(M:ℝ)^2 + 1/(M:ℝ)^2 by ring]
  apply add_le_add
  · refine alt_mono _ _ (fun y => w (x,y)) (fun _ _ => by unfold w; positivity)
      ?_ _ (by positivity) (fun _ => hb _ (by omega))
    intro i j _ hij hj
    exact w_anti_row hm x j i (by omega) (by omega)
  · refine alt_anti _ _ (fun y => w (x,y)) (fun _ _ => by unfold w; positivity)
      ?_ _ (by positivity) (fun _ => hb _ (by omega))
    intro i j hi hij _
    exact w_anti_row hm x i j (by omega) (by omega)

/-- A square or a diamond with centred rows, truncated to the inner square.
There are at most 5M rows. Each discarded row consists of two alternating
intervals on which the endpoint weight is at most 1/M². -/
private theorem truncate_rows (M : ℕ) (hm : 0 < M) (Q : Finset (ℤ × ℤ)) (N : ℤ → ℕ)
    (inside : box M ⊆ Q) (upper : ∀ x, N x ≤ 2*M)
    (shape : ∀ x y : ℤ, (x,y) ∈ Q ↔ x.natAbs ≤ 2*M ∧ y.natAbs ≤ N x) :
    |(∑ p ∈ Q, ch p * w p) - A M| ≤ 10 / (M:ℝ) := by
  let J := Icc (-((2*M:ℕ):ℤ)) ((2*M:ℕ):ℤ)
  have eq : Q \ box M = (J ×ˢ J).filter fun p => p ∈ Q \ box M := by
    ext ⟨x,y⟩
    rw [mem_filter]
    change _ ↔ (x,y) ∈ box (2*M) ∧ _
    simp only [mem_sdiff, shape, in_box]
    have := upper x
    omega
  let l := fun x : ℤ => if x.natAbs ≤ M then M+1 else 0
  have row (x : ℤ) (hx : x ∈ J) :
      J.filter (fun y => (x,y) ∈ Q \ box M) = slices (l x) (N x) := by
    ext y
    simp only [J, mem_filter, mem_Icc, mem_sdiff, shape, in_box, in_slices, l] at hx ⊢
    have := upper x
    split <;> omega
  have hrow (x : ℤ) (hx : x ∈ J) :
      |∑ y ∈ J, if (x,y) ∈ Q \ box M then ch (x,y) * w (x,y) else 0| ≤
        2/(M:ℝ)^2 := by
    rw [← sum_filter, row x hx]
    apply slices_bound M hm
    unfold l
    split <;> omega
  have size : (#J:ℝ) ≤ 5 * (M:ℝ) := by
    have size' : #J ≤ 5*M := by
      rw [show #J = _ from Int.card_Icc _ _]
      omega
    exact_mod_cast size'
  rw [A, ← sum_sdiff_eq_sub inside, eq, sum_filter, sum_product]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hrow).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans_eq ?_
  field_simp
  ring

/-- Finite double-scale identity with explicit error. Two rotations exchange
squares and diamonds, and the cancellation estimate permits both signed
outer sums to be replaced by the signed inner square. -/
theorem diamond_bound (M : ℕ) (hm : 0 < M) :
    |2 * A M - (S M - S (2*M))| ≤ 20 / (M:ℝ) := by
  have hs := truncate_rows M hm (box (2*M)) (fun _ => 2*M)
    (by rintro ⟨x,y⟩; rw [in_box, in_box]; omega) (fun _ => le_rfl) (in_box (2*M))
  have hd := truncate_rows M hm (diamond (2*M)) (fun x => 2*M-x.natAbs)
    (by rintro ⟨x,y⟩; rw [in_box, in_diamond]; omega) (fun _ => Nat.sub_le _ _)
    (by intro x y; rw [in_diamond]; dsimp only; omega)
  rw [← rotate_twice, abs_sub_comm,
    show ∀ a b c : ℝ, a + b - 2*c = (a-c)+(b-c) by intros; ring]
  exact (abs_add_le _ _).trans ((add_le_add hs hd).trans_eq (by ring))

#print axioms diamond_bound
end Meeting.Three
