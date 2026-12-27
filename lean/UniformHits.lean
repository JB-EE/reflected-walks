import Projection

/-!
# First meeting location under the uniform start (Section 5)

Every same-color pair of torus points is used once as an initial state.
For a fixed list of attempts by both walkers, the first hit of one signed
diagonal is uniform in its first coordinate, conditional on hitting by the
end of the list. The proof counts a bijection, without any division.
Summing the four single-diagonal bounds gives the bound for the union,
including meetings at time zero and points lying on multiple diagonals.
-/

namespace ReflectedWalks.UniformHits
open Images Projection

abbrev Start (n : Nat) := Point n × Point n
abbrev Signs := Bool × Bool
abbrev Move := Dir × Dir
abbrev History := List Move

variable {n : Nat}

section Counting

variable {α β : Type}

/-- The ordered product of two finite enumerations. -/
def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

theorem mem_pairs {xs : List α} {ys : List β} {p : α × β} :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  obtain ⟨a,b⟩ := p
  simp [pairs, List.mem_flatMap]

theorem length_pairs (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem nodup_pairs {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) hy
  · apply List.Pairwise.imp _ hx
    intro a b h x hx' y hy' e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy'
    exact h (congrArg Prod.fst e)

private theorem count_nodup [DecidableEq α] (a : α) {xs : List α} (h : xs.Nodup) :
    xs.count a = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    by_cases hx : x = a
    · subst x
      simp [List.count_cons, List.count_eq_zero_of_not_mem hn]
    · simp [List.count_cons, ih ht, hx, Ne.symm hx]

private theorem bijection_length [DecidableEq β] (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) (f : α → β)
    (inj : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b)
    (cover : ∀ b, b ∈ ys ↔ ∃ a, a ∈ xs ∧ f a = b) :
    xs.length = ys.length := by
  have hd : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun ha hb h e => h (inj _ ha _ hb e)) hx
  have hp : (xs.map f).Perm ys := by
    apply List.perm_iff_count.mpr
    intro b
    rw [count_nodup b hd, count_nodup b hy]
    simp only [List.mem_map, cover]
  simpa only [List.length_map] using hp.length_eq

private theorem finRange_mem {m : Nat} (a : Fin m) : a ∈ List.finRange m := by
  refine List.mem_iff_getElem.mpr ⟨a.val, by simp, ?_⟩
  rw [List.getElem_finRange]
  exact Fin.ext rfl

private theorem finRange_nodup (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij e
  rw [List.getElem_finRange, List.getElem_finRange] at e
  exact Nat.ne_of_lt hij (congrArg Fin.val e)

end Counting

def torus (n : Nat) : List (Point n) :=
  pairs (List.finRange (2 * n)) (List.finRange (2 * n))

theorem torus_mem (p : Point n) : p ∈ torus n :=
  mem_pairs.mpr ⟨finRange_mem _, finRange_mem _⟩

theorem torus_nodup (n : Nat) : (torus n).Nodup :=
  nodup_pairs (finRange_nodup _) (finRange_nodup _)

theorem torus_length (n : Nat) : (torus n).length = (2 * n) ^ 2 := by
  simp [torus, length_pairs, Nat.pow_two]

def sameColor (p : Start n) : Bool :=
  decide ((p.1.1.val + p.1.2.val) % 2 = (p.2.1.val + p.2.2.val) % 2)

/-- Enumeration of Ω, prior to killing or conditioning on survival. -/
def starts (n : Nat) : List (Start n) :=
  (pairs (torus n) (torus n)).filter sameColor

theorem starts_mem (p : Start n) :
    p ∈ starts n ↔ sameColor p = true :=
  List.mem_filter.trans (and_iff_right (mem_pairs.mpr ⟨torus_mem _, torus_mem _⟩))

theorem starts_nodup (n : Nat) : (starts n).Nodup :=
  List.Pairwise.filter _ (nodup_pairs (torus_nodup _) (torus_nodup _))

private def reverseAxis (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * n - 1 - i.val, by omega⟩

private def swapColor (s : Start n) : Start n :=
  (s.1, (reverseAxis s.2.1, s.2.2))

private theorem swapColor_twice (s : Start n) : swapColor (swapColor s) = s := by
  have h (i : Fin (2 * n)) : reverseAxis (reverseAxis i) = i := by
    apply Fin.ext
    simp only [reverseAxis]
    omega
  simp only [swapColor, h]

private theorem swapColor_color (p : Start n) : sameColor (swapColor p) = !sameColor p := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameColor, swapColor, reverseAxis,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private theorem split_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp only [List.filter_cons, h, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Ω occupies half the torus square. -/
theorem starts_size (n : Nat) : 2 * (starts n).length = (2 * n) ^ 4 := by
  let all := pairs (torus n) (torus n)
  let other := all.filter fun s => !sameColor s
  have hother (s : Start n) : s ∈ other ↔ sameColor s = false := by
    simp only [other, all, List.mem_filter, mem_pairs, torus_mem, true_and, Bool.not_eq_true']
  have he : (starts n).length = other.length := by
    apply bijection_length _ _ (starts_nodup _) (List.Pairwise.filter _
      (nodup_pairs (torus_nodup _) (torus_nodup _))) swapColor
    · intro a _ b _ h
      simpa only [swapColor_twice] using congrArg swapColor h
    · intro s
      rw [hother]
      constructor
      · intro h
        exact ⟨swapColor s, (starts_mem _).mpr (by rw [swapColor_color, h]; rfl),
          swapColor_twice s⟩
      · rintro ⟨a, ha, rfl⟩
        rw [swapColor_color, (starts_mem _).mp ha]
        rfl
  calc
    2 * (starts n).length = (starts n).length + other.length := by omega
    _ = all.length := split_length sameColor all
    _ = (2 * n) ^ 4 := by
      rw [length_pairs, torus_length, ← Nat.pow_add]

/-! ## Translation of the four signed diagonals -/

private def addCoord (i j : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if i.val + j.val < 2 * n then i.val + j.val else i.val + j.val - 2 * n,
    by split <;> omega⟩

private def negate (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨flip n i.val, flip_lt i.isLt⟩

private def signedCoord (b : Bool) (i : Fin (2 * n)) : Fin (2 * n) :=
  if b then negate i else i

def reflect (σ : Signs) (a : Point n) : Point n :=
  (signedCoord σ.1 a.1, signedCoord σ.2 a.2)

def translate (v a : Point n) : Point n :=
  (addCoord a.1 v.1, addCoord a.2 v.2)

def shift (σ : Signs) (v : Point n) (s : Start n) : Start n :=
  (translate v s.1, translate (reflect σ v) s.2)

private theorem addCoord_comm (i j : Fin (2 * n)) : addCoord i j = addCoord j i := by
  apply Fin.ext
  simp only [addCoord, Nat.add_comm i.val j.val]

private theorem addCoord_cancel {i j k : Fin (2 * n)} (h : addCoord i k = addCoord j k) :
    i = j := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [addCoord] at hv
  split at hv <;> split at hv <;> omega

private theorem addCoord_inv (i j : Fin (2 * n)) :
    addCoord (addCoord j (negate i)) i = j := by
  apply Fin.ext
  simp only [addCoord, negate, Images.flip]
  repeat' split
  all_goals omega

private theorem addCoord_sign (b : Bool) (i j : Fin (2 * n)) :
    signedCoord b (addCoord i j) = addCoord (signedCoord b i) (signedCoord b j) := by
  cases b
  · rfl
  · apply Fin.ext
    simp only [signedCoord, ↓reduceIte, negate, addCoord, Images.flip]
    repeat' split
    all_goals omega

theorem translate_comm (v a : Point n) : translate v a = translate a v :=
  Prod.ext (addCoord_comm _ _) (addCoord_comm _ _)

theorem translate_cancel {a b v : Point n} (h : translate v a = translate v b) :
    a = b :=
  Prod.ext (addCoord_cancel (congrArg Prod.fst h)) (addCoord_cancel (congrArg Prod.snd h))

theorem translate_onto (v a : Point n) : ∃ b, translate v b = a :=
  ⟨translate (negate v.1, negate v.2) a, Prod.ext (addCoord_inv _ _) (addCoord_inv _ _)⟩

theorem shift_cancel {σ : Signs} {v : Point n} {s t : Start n}
    (h : shift σ v s = shift σ v t) : s = t :=
  Prod.ext (translate_cancel (congrArg Prod.fst h)) (translate_cancel (congrArg Prod.snd h))

theorem shift_onto (σ : Signs) (v : Point n) (s : Start n) :
    ∃ t, shift σ v t = s := by
  obtain ⟨a, ha⟩ := translate_onto v s.1
  obtain ⟨b, hb⟩ := translate_onto (reflect σ v) s.2
  exact ⟨(a, b), Prod.ext ha hb⟩

theorem reflect_translate (σ : Signs) (v a : Point n) :
    reflect σ (translate v a) = translate (reflect σ v) (reflect σ a) :=
  Prod.ext (addCoord_sign _ _ _) (addCoord_sign _ _ _)

def parity (a : Point n) : Nat := (a.1.val + a.2.val) % 2

theorem parity_reflect (σ : Signs) (a : Point n) :
    parity (reflect σ a) = parity a := by
  have hi (b : Bool) (i : Fin (2 * n)) : (signedCoord b i).val % 2 = i.val % 2 := by
    cases b
    · rfl
    · simp only [signedCoord, ↓reduceIte, negate, Images.flip]
      split <;> omega
  simp only [parity, reflect]
  rw [Nat.add_mod, hi, hi, ← Nat.add_mod]

private theorem parity_translate (v a : Point n) :
    parity (translate v a) = (parity a + parity v) % 2 := by
  simp only [parity, translate, addCoord, Nat.mod_add_mod, Nat.add_mod_mod]
  split <;> split <;> omega

theorem shift_preserves_start (σ : Signs) (v : Point n) (s : Start n) :
    shift σ v s ∈ starts n ↔ s ∈ starts n := by
  rw [starts_mem, starts_mem]
  change decide (parity (translate v s.1) = parity (translate (reflect σ v) s.2)) =
    true ↔ decide (parity s.1 = parity s.2) = true
  rw [decide_eq_true_eq, decide_eq_true_eq, parity_translate, parity_translate, parity_reflect]
  have hp (a : Point n) : parity a < 2 := Nat.mod_lt _ (by decide)
  have h₁ := hp s.1
  have h₂ := hp s.2
  omega

private theorem addCoord_prev (i j : Fin (2 * n)) :
    prev (addCoord i j) = addCoord (prev i) j := by
  apply Fin.ext
  simp only [prev, addCoord]
  repeat' split
  all_goals omega

private theorem addCoord_next (i j : Fin (2 * n)) :
    nextCoord (addCoord i j) = addCoord (nextCoord i) j := by
  apply Fin.ext
  simp only [nextCoord, addCoord]
  repeat' split
  all_goals omega

theorem translate_step (v a : Point n) (d : Dir) :
    torusStep (translate v a) d = translate v (torusStep a d) := by
  cases d <;> simp only [translate, torusStep, addCoord_prev, addCoord_next]

def move (d : Move) (s : Start n) : Start n :=
  (torusStep s.1 d.1, torusStep s.2 d.2)

theorem shift_step (σ : Signs) (v : Point n) (d : Move) (s : Start n) :
    move d (shift σ v s) = shift σ v (move d s) := by
  simp only [move, shift, translate_step]

/-! ## First visits along a fixed history -/

def diagonal (σ : Signs) (s : Start n) : Bool := decide (s.2 = reflect σ s.1)

def meeting (s : Start n) : Bool := decide (project s.1 = project s.2)

theorem diagonal_shift (σ : Signs) (v : Point n) (s : Start n) :
    diagonal σ (shift σ v s) = diagonal σ s := by
  apply Bool.eq_iff_iff.mpr
  simp only [diagonal, decide_eq_true_eq, shift, reflect_translate]
  exact ⟨translate_cancel, congrArg (translate _)⟩

theorem meeting_diagonals (s : Start n) :
    meeting s = true ↔
      diagonal (false, false) s = true ∨ diagonal (true, false) s = true ∨
      diagonal (false, true) s = true ∨ diagonal (true, true) s = true := by
  rw [meeting, decide_eq_true_eq, meeting_iff]
  simp only [diagonal, decide_eq_true_eq, reflect,
    Prod.ext_iff, signedCoord, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, negate]
  rw [and_or_left, or_and_right, or_and_right, or_assoc]

/-- Read the start before the first step, even when the list is empty.
Once the test succeeds, the unused suffix cannot affect the answer. -/
def first (test : Start n → Bool) : History → Start n → Option (Point n)
  | [], s => if test s then some s.1 else none
  | d :: w, s => if test s then some s.1 else first test w (move d s)

theorem first_shift (σ : Signs) (v : Point n) (w : History) (s : Start n) :
    first (diagonal σ) w (shift σ v s) =
      (first (diagonal σ) w s).map (translate v) := by
  induction w generalizing s with
  | nil =>
    simp only [first, diagonal_shift]
    split <;> rfl
  | cons d w ih =>
    simp only [first, diagonal_shift, shift_step, ih]
    split <;> rfl

/-- Among the four single-diagonal first visits, at least one agrees
with the union's first visit. There is no disjointness assumption. -/
theorem first_union (w : History) (s : Start n) (z : Point n)
    (hit : first meeting w s = some z) :
    first (diagonal (false, false)) w s = some z ∨
    first (diagonal (true, false)) w s = some z ∨
    first (diagonal (false, true)) w s = some z ∨
    first (diagonal (true, true)) w s = some z := by
  induction w generalizing s with
  | nil =>
    by_cases hm : meeting s = true
    · simp only [first, if_pos hm, Option.some.injEq] at hit
      rcases (meeting_diagonals s).mp hm with h | h | h | h <;> simp [first, h, hit]
    · simp [first, hm] at hit
  | cons d w ih =>
    by_cases hm : meeting s = true
    · simp only [first, if_pos hm, Option.some.injEq] at hit
      rcases (meeting_diagonals s).mp hm with h | h | h | h <;> simp [first, h, hit]
    · simp only [first, if_neg hm] at hit
      rw [meeting_diagonals, not_or, not_or, not_or] at hm
      simp only [first, if_neg hm.1, if_neg hm.2.1, if_neg hm.2.2.1, if_neg hm.2.2.2]
      exact ih _ hit

/-- All starts whose first hit of the given set is at z by the horizon. -/
def atSite (test : Start n → Bool) (w : History) (z : Point n) : List (Start n) :=
  (starts n).filter fun s => decide (first test w s = some z)

/-- All starts hitting the given set by the horizon. -/
def hits (test : Start n → Bool) (w : History) : List (Start n) :=
  (starts n).filter fun s => (first test w s).isSome

private theorem mem_atSite (test : Start n → Bool) (w : History) (z : Point n)
    (s : Start n) : s ∈ atSite test w z ↔ s ∈ starts n ∧ first test w s = some z := by
  simp only [atSite, List.mem_filter, decide_eq_true_eq]

/-- Exact finite-time uniformity for one sign, even with the entire
move history fixed. The map sends (v,s) to (a+v,b+σv). A hit at z
moves to z+v, so its new location determines v uniquely. -/
theorem single_uniform (σ : Signs) (w : History) (z : Point n) :
    (2 * n) ^ 2 * (atSite (diagonal σ) w z).length = (hits (n := n) (diagonal σ) w).length := by
  let f (p : Point n × Start n) := shift σ p.1 p.2
  have shifted (p : Point n × Start n)
      (hp : p ∈ pairs (torus n) (atSite (diagonal σ) w z)) :
      first (diagonal σ) w (f p) = some (translate z p.1) := by
    have hh := ((mem_atSite _ _ _ _).mp (mem_pairs.mp hp).2).2
    rw [show f p = _ from rfl, first_shift, hh, Option.map_some', translate_comm]
  rw [← torus_length, ← length_pairs]
  apply bijection_length _ _ (nodup_pairs (torus_nodup _) (List.Pairwise.filter _
    (starts_nodup _))) (List.Pairwise.filter _ (starts_nodup _)) f
  · intro p hp q hq e
    have h := shifted p hp
    rw [e, shifted q hq] at h
    have hv := translate_cancel (Option.some.inj h).symm
    unfold f at e
    rw [hv] at e
    exact Prod.ext hv (shift_cancel e)
  · intro s
    rw [List.mem_filter]
    constructor
    · rintro ⟨hs, hh⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hh
      obtain ⟨v, hv⟩ := translate_onto z a
      obtain ⟨t, rfl⟩ := shift_onto σ v s
      refine ⟨(v, t), mem_pairs.mpr ⟨torus_mem _, (mem_atSite _ _ _ _).mpr
        ⟨(shift_preserves_start _ _ _).mp hs, ?_⟩⟩, rfl⟩
      rw [first_shift, ← hv, translate_comm z v] at ha
      cases e : first (diagonal σ) w t with
      | none => simp [e] at ha
      | some b =>
        rw [e, Option.map_some'] at ha
        exact congrArg some (translate_cancel (Option.some.inj ha))
    · rintro ⟨p, hp, rfl⟩
      have hs := ((mem_atSite _ _ _ _).mp (mem_pairs.mp hp).2).1
      exact ⟨(shift_preserves_start _ _ _).mpr hs, by rw [shifted p hp]; rfl⟩

private theorem union_bound {α : Type} (xs : List α) (p a b c d : α → Bool)
    (incl : ∀ x, p x = true → a x = true ∨ b x = true ∨ c x = true ∨ d x = true) :
    (xs.filter p).length ≤ (xs.filter a).length + (xs.filter b).length +
      (xs.filter c).length + (xs.filter d).length := by
  simp only [← List.countP_eq_length_filter]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    by_cases hp : p x = true
    · rw [if_pos hp]
      rcases incl x hp with h | h | h | h <;> rw [if_pos h] <;> omega
    · rw [if_neg hp]
      omega

/-- For every fixed history, the required fraction of all starts in Ω
is at most 4/L². -/
theorem uniform_history (w : History) (z : Point n) :
    (2 * n) ^ 2 * (atSite meeting w z).length ≤ 4 * (starts n).length := by
  have one (σ : Signs) : (2 * n) ^ 2 * (atSite (diagonal σ) w z).length ≤
      (starts n).length := by
    rw [single_uniform]
    exact List.length_filter_le _ _
  have hu : (atSite meeting w z).length ≤
      (atSite (diagonal (false, false)) w z).length +
      (atSite (diagonal (true, false)) w z).length +
      (atSite (diagonal (false, true)) w z).length +
      (atSite (diagonal (true, true)) w z).length := by
    unfold atSite
    apply union_bound
    simp only [decide_eq_true_eq]
    exact fun s => first_union w s z
  have h := Nat.mul_le_mul_left ((2 * n) ^ 2) hu
  simp only [Nat.mul_add] at h
  have h₁ := one (false, false)
  have h₂ := one (true, false)
  have h₃ := one (false, true)
  have h₄ := one (true, true)
  omega

/-! ## The uniform path count at an arbitrary finite horizon -/

def dirs : List Dir := [.west, .east, .south, .north]

private theorem dirs_mem (d : Dir) : d ∈ dirs := by
  cases d <;> simp [dirs]

private theorem dirs_nodup : dirs.Nodup := by
  simp [dirs, List.nodup_cons]

/-- All ordered pairs of attempted directions at each of t ticks. -/
def histories : Nat → List History
  | 0 => [[]]
  | t + 1 => (pairs (pairs dirs dirs) (histories t)).map (fun p => p.1 :: p.2)

theorem histories_mem (t : Nat) (w : History) : w ∈ histories t ↔ w.length = t := by
  induction t generalizing w with
  | zero => simp [histories]
  | succ t ih =>
    rw [histories, List.mem_map]
    cases w with
    | nil => simp
    | cons m w =>
      constructor
      · rintro ⟨⟨d, u⟩, h, e⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact congrArg Nat.succ ((ih u).mp (mem_pairs.mp h).2)
      · intro he
        exact ⟨(m, w), mem_pairs.mpr ⟨mem_pairs.mpr ⟨dirs_mem _, dirs_mem _⟩,
          (ih w).mpr (Nat.succ.inj he)⟩, rfl⟩

theorem histories_nodup (t : Nat) : (histories t).Nodup := by
  induction t with
  | zero => simp [histories, List.nodup_cons]
  | succ t ih =>
    rw [histories]
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (nodup_pairs (nodup_pairs dirs_nodup dirs_nodup) ih)
    intro p q h e
    exact h (Prod.ext (List.cons.inj e).1 (List.cons.inj e).2)

theorem histories_length (t : Nat) : (histories t).length = 16 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [histories, List.length_map, length_pairs, length_pairs, ih, Nat.pow_succ']
    rfl

/-- Every outcome in this list has the same weight. Distinct attempted
directions remain distinct even when the resulting torus steps coincide. -/
def outcomes (n t : Nat) : List (History × Start n) := pairs (histories t) (starts n)

theorem outcomes_mem (t : Nat) (w : History) (s : Start n) :
    (w, s) ∈ outcomes n t ↔ w.length = t ∧ sameColor s = true := by
  simp only [outcomes, mem_pairs, histories_mem, starts_mem]

theorem outcomes_nodup (n t : Nat) : (outcomes n t).Nodup :=
  nodup_pairs (histories_nodup _) (starts_nodup _)

theorem outcomes_length (n t : Nat) :
    (outcomes n t).length = 16 ^ t * (starts n).length := by
  rw [outcomes, length_pairs, histories_length]

/-- Numerator of P_μ(τ ≤ t, A_τ = z), with denominator |Ω| · 16^t. -/
def hitPaths (t : Nat) (z : Point n) : List (History × Start n) :=
  (outcomes n t).filter fun p => decide (first meeting p.1 p.2 = some z)

/-- Section 5, first assertion for μ, through any finite horizon.
In particular the bound does not depend on the horizon. -/
theorem uniform_hits (t : Nat) (z : Point n) :
    (2 * n) ^ 2 * (hitPaths t z).length ≤ 4 * (outcomes n t).length := by
  unfold hitPaths outcomes
  generalize histories t = ws
  induction ws with
  | nil => simp [pairs]
  | cons w ws ih =>
    unfold pairs at *
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
      List.length_map, List.length_append, List.length_map, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (uniform_history w z) ih

/-! ## Infinite direction sequences, with only the start randomized -/

/-- The first t ticks of a possibly infinite deterministic history. -/
def initial (w : Nat → Move) : Nat → History
  | 0 => []
  | t + 1 => initial w t ++ [w t]

private theorem first_append (u v : History) (s : Start n) (z : Point n)
    (h : first meeting u s = some z) : first meeting (u ++ v) s = some z := by
  induction u generalizing s with
  | nil =>
    cases v <;> by_cases e : meeting s = true <;> simp [first, e] at h ⊢ <;> exact h
  | cons d u ih =>
    by_cases e : meeting s = true
    · simpa only [List.cons_append, first, if_pos e] using
        (show first meeting (d :: u) s = some z from h)
    · simp only [first, if_neg e] at h
      rw [List.cons_append, first, if_neg e]
      exact ih _ h

private theorem first_persists (w : Nat → Move) (s : Start n) (z : Point n)
    {r t : Nat} (le : r ≤ t) (h : first meeting (initial w r) s = some z) :
    first meeting (initial w t) s = some z := by
  induction le with
  | refl => exact h
  | step _ ih => exact first_append _ _ _ _ ih

private theorem common_horizon {α : Type} (xs : List α) (p : Nat → α → Prop)
    (mono : ∀ x, ∀ {r t : Nat}, r ≤ t → p r x → p t x) :
    ∃ t, ∀ x, x ∈ xs → (∃ r, p r x) → p t x := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨t, ht⟩ := ih
    have h : ∃ r, (∃ k, p k x) → p r x := by
      by_cases hx : ∃ k, p k x
      · obtain ⟨r, hr⟩ := hx
        exact ⟨r, fun _ => hr⟩
      · exact ⟨0, fun he => (hx he).elim⟩
    obtain ⟨r, hr⟩ := h
    refine ⟨max r t, ?_⟩
    intro a ha he
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact mono _ (Nat.le_max_left _ _) (hr he)
    · exact mono _ (Nat.le_max_right _ _) (ht _ hmem he)

/-- No tail estimate is needed for a fixed infinite sequence of attempts.
Since Ω is finite, all starts ever giving a first meeting at z do so by a
common horizon, which is allowed to depend on the sequence. -/
theorem uniform_infinite (w : Nat → Move) (z : Point n) :
    ∃ good : List (Start n), good.Nodup ∧
      (∀ s, s ∈ good ↔ s ∈ starts n ∧ ∃ t, first meeting (initial w t) s = some z) ∧
      (2 * n) ^ 2 * good.length ≤ 4 * (starts n).length := by
  obtain ⟨t, ht⟩ := common_horizon (starts n)
    (fun r s => first meeting (initial w r) s = some z)
    (fun s => first_persists w s z)
  refine ⟨atSite meeting (initial w t) z, List.Pairwise.filter _ (starts_nodup _),
    ?_, uniform_history _ _⟩
  intro s
  rw [mem_atSite]
  exact ⟨fun h => ⟨h.1, t, h.2⟩, fun h => ⟨h.1, ht s h.1 h.2⟩⟩

#print axioms starts_size
#print axioms shift_preserves_start
#print axioms shift_step
#print axioms meeting_diagonals
#print axioms first_shift
#print axioms first_union
#print axioms single_uniform
#print axioms uniform_history
#print axioms outcomes_mem
#print axioms outcomes_nodup
#print axioms outcomes_length
#print axioms uniform_hits
#print axioms uniform_infinite

end ReflectedWalks.UniformHits
