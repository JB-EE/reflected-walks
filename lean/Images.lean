import Std

/-!
# The four reflected images (Sections 2 and 3)

A torus point is represented by two coordinates in [0, 2n). We evaluate
a sign-invariant kernel on the two *unsigned* circular distances. This
avoids any assumption of symmetry under exchanging the axes. Every sign
is a separate summand, including signs fixing a boundary coordinate.
-/

namespace ReflectedWalks.Images

abbrev Point (n : Nat) := Fin (2 * n) × Fin (2 * n)

/-- The folding map, also allowing the representative 2n for zero. -/
def fold (n u : Nat) : Nat := min u (2 * n - u)

/-- The representative of -u modulo 2n, for 0 ≤ u < 2n. -/
def flip (n u : Nat) : Nat := if u = 0 then 0 else 2 * n - u

/-- Unsigned circular distance. The two truncated subtractions sum to |u-v|. -/
def dist (n u v : Nat) : Nat := fold n ((u - v) + (v - u))

/-- Unsigned representative of 2u, computed after folding u. -/
def twice (n u : Nat) : Nat := fold n (2 * fold n u)

def project {n : Nat} (a : Point n) : Nat × Nat :=
  (fold n a.1.val, fold n a.2.val)

theorem fold_eq_iff {n u v : Nat} (hu : u < 2 * n) (hv : v < 2 * n) :
    fold n u = fold n v ↔ v = u ∨ v = flip n u := by
  unfold fold flip
  split <;> omega

/-- The meeting set is the union of the four signed diagonals. -/
theorem meeting_iff {n : Nat} (a b : Point n) :
    project a = project b ↔
      (b.1.val = a.1.val ∨ b.1.val = flip n a.1.val) ∧
      (b.2.val = a.2.val ∨ b.2.val = flip n a.2.val) := by
  unfold project
  rw [Prod.mk.injEq, fold_eq_iff a.1.isLt b.1.isLt, fold_eq_iff a.2.isLt b.2.isLt]

theorem flip_lt {n u : Nat} (hu : u < 2 * n) : flip n u < 2 * n := by
  unfold flip
  split <;> omega

theorem dist_zero_iff {n u v : Nat} (hu : u < 2 * n) (hv : v < 2 * n) :
    dist n u v = 0 ↔ u = v := by
  unfold dist fold
  omega

theorem twice_zero_iff {n u : Nat} (hu : u < 2 * n) :
    twice n u = 0 ↔ u = 0 ∨ u = n := by
  unfold twice fold
  omega

theorem dist_flip {n u : Nat} (hu : u < 2 * n) :
    dist n u (flip n u) = twice n u := by
  unfold dist twice flip fold
  split <;> omega

/-- At a collision the two one-dimensional contributions are 0 and
the folded double. Both may be 0, so this is an ordered-pair alternative. -/
theorem distance_pair {n u v : Nat} (hu : u < 2 * n) (hv : v < 2 * n)
    (h : fold n u = fold n v) :
    (dist n v u = 0 ∧ dist n v (flip n u) = twice n u) ∨
    (dist n v u = twice n u ∧ dist n v (flip n u) = 0) := by
  rcases (fold_eq_iff hu hv).mp h with rfl | rfl
  · exact Or.inl ⟨(dist_zero_iff hu hu).mpr rfl, dist_flip hu⟩
  · have hf := flip_lt hu
    refine Or.inr ⟨?_, (dist_zero_iff hf hf).mpr rfl⟩
    rw [← dist_flip hu]
    unfold dist
    rw [Nat.add_comm]

section Kernel

variable {α : Type} [Add α]

/-- The potential W. The columns correspond to the first sign and the
rows to the second. -/
def W {n : Nat} (K : Nat → Nat → α) (a b : Point n) : α :=
  let x := dist n b.1.val a.1.val
  let x' := dist n b.1.val (flip n a.1.val)
  let y := dist n b.2.val a.2.val
  let y' := dist n b.2.val (flip n a.2.val)
  (K x y + K x' y) + (K x y' + K x' y')

/-- The three other images, including any copies of the origin. -/
def trace {n : Nat} (K : Nat → Nat → α) (a : Point n) : α :=
  K (twice n a.1.val) 0 +
    (K 0 (twice n a.2.val) + K (twice n a.1.val) (twice n a.2.val))

private theorem sum_pair (comm : ∀ x y : α, x + y = y + x)
    {n u v : Nat} (hu : u < 2 * n) (hv : v < 2 * n)
    (h : fold n u = fold n v) (f : Nat → α) :
    f (dist n v u) + f (dist n v (flip n u)) = f 0 + f (twice n u) := by
  rcases distance_pair hu hv h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, comm]

/-- Section 3, W(a,b) = G(0) + h(a) at every meeting. The two algebraic
laws are explicit so the result applies to any commutative additive semigroup. -/
theorem W_at_meeting (comm : ∀ x y : α, x + y = y + x)
    (assoc : ∀ x y z : α, (x + y) + z = x + (y + z))
    {n : Nat} (K : Nat → Nat → α) (a b : Point n) (h : project a = project b) :
    W K a b = K 0 0 + trace K a := by
  unfold project at h
  obtain ⟨hx, hy⟩ := Prod.mk.inj h
  let row := fun y => K (dist n b.1.val a.1.val) y +
    K (dist n b.1.val (flip n a.1.val)) y
  calc
    W K a b = row 0 + row (twice n a.2.val) :=
      sum_pair comm a.2.isLt b.2.isLt hy row
    _ = (K 0 0 + K (twice n a.1.val) 0) +
          (K 0 (twice n a.2.val) + K (twice n a.1.val) (twice n a.2.val)) := by
      have hx' (y : Nat) : row y = K 0 y + K (twice n a.1.val) y :=
        sum_pair comm a.1.isLt b.1.isLt hx (fun x => K x y)
      rw [hx', hx']
    _ = K 0 0 + trace K a := assoc _ _ _

/-- Section 3, W(x_c) = 4G(n,n), written without scalar multiplication. -/
theorem W_at_corners {n : Nat} (hn : 0 < n) (K : Nat → Nat → α) :
    let lo : Fin (2 * n) := ⟨0, by omega⟩
    let hi : Fin (2 * n) := ⟨n, by omega⟩
    W (n := n) K (lo, lo) (hi, hi) = (K n n + K n n) + (K n n + K n n) := by
  have hd : dist n n 0 = n := by unfold dist fold; omega
  simp [W, flip, hd]

end Kernel

/-- The indicator kernel counts sign choices giving zero displacement. -/
def contact (x y : Nat) : Nat := if x = 0 ∧ y = 0 then 1 else 0

def multiplicity (n u : Nat) : Nat := if u = 0 ∨ u = n then 2 else 1

/-- A nonmeeting gives zero contacts. A meeting gives one in the interior,
two on an open edge and four at a corner (including the case n = 1). -/
theorem count_contacts {n : Nat} (a b : Point n) :
    W contact a b =
      if project a = project b then multiplicity n a.1.val * multiplicity n a.2.val
      else 0 := by
  split
  next h =>
    rw [W_at_meeting Nat.add_comm Nat.add_assoc contact a b h]
    by_cases hx : a.1.val = 0 ∨ a.1.val = n <;>
      by_cases hy : a.2.val = 0 ∨ a.2.val = n <;>
      simp [trace, contact, twice_zero_iff a.1.isLt, twice_zero_iff a.2.isLt,
        multiplicity, hx, hy]
  next h =>
    rw [meeting_iff] at h
    by_cases hx : b.1.val = a.1.val ∨ b.1.val = flip n a.1.val
    · have hy : ¬(b.2.val = a.2.val ∨ b.2.val = flip n a.2.val) := fun e => h ⟨hx, e⟩
      simp [W, contact, dist_zero_iff b.2.isLt a.2.isLt,
        dist_zero_iff b.2.isLt (flip_lt a.2.isLt),
        show b.2.val ≠ a.2.val from fun e => hy (Or.inl e),
        show b.2.val ≠ flip n a.2.val from fun e => hy (Or.inr e)]
    · simp [W, contact, dist_zero_iff b.1.isLt a.1.isLt,
        dist_zero_iff b.1.isLt (flip_lt a.1.isLt),
        show b.1.val ≠ a.1.val from fun e => hx (Or.inl e),
        show b.1.val ≠ flip n a.1.val from fun e => hx (Or.inr e)]

#print axioms meeting_iff
#print axioms distance_pair
#print axioms W_at_meeting
#print axioms W_at_corners
#print axioms count_contacts

end ReflectedWalks.Images
