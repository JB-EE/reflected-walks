import Std

/-!
# Two synchronous reflected walks on three sites per side

Each tick has 16 equally likely ordered pairs of attempted directions. Counts
therefore have denominator 16^t at time t. All probability equalities below
are cross-multiplied over the naturals.
-/

namespace Reflected.SmallGrid

inductive Coord where
  | lo | mid | hi
  deriving DecidableEq

abbrev Site := Coord × Coord

inductive Dir where
  | west | east | south | north

/- At either endpoint both attempts on that axis lead to the middle. -/
def dec : Coord → Coord
  | .mid => .lo
  | _ => .mid

def inc : Coord → Coord
  | .mid => .hi
  | _ => .mid

def move (p : Site) : Dir → Site
  | .west  => (dec p.1, p.2)
  | .east  => (inc p.1, p.2)
  | .south => (p.1, dec p.2)
  | .north => (p.1, inc p.2)

def sum4 (f : Dir → Nat) : Nat :=
  f .west + f .east + f .south + f .north

abbrev Counts := Site → Site → Nat

/- Force the two coordinates before a recursive call. Equal sites reached by
different histories then share the same small expressions in the kernel. -/
private def onCoord (x : Coord) (f : Coord → Nat) : Nat :=
  match x with
  | .lo => f .lo
  | .mid => f .mid
  | .hi => f .hi

private def onSite (p : Site) (f : Site → Nat) : Nat :=
  onCoord p.1 fun x => onCoord p.2 fun y => f (x, y)

private theorem onSite_eq (p : Site) (f : Site → Nat) : onSite p f = f p := by
  rcases p with ⟨x, y⟩
  cases x <;> cases y <;> rfl

/-- Keep multiplicities. Both walkers move before the next test for equality. -/
def tick (f : Counts) (p q : Site) : Nat :=
  sum4 fun d => onSite (move p d) fun p' =>
    sum4 fun e => onSite (move q e) fun q' => f p' q'

private theorem sum4_congr (a b : Dir → Nat) (h : ∀ d, a d = b d) :
    sum4 a = sum4 b := by
  unfold sum4
  rw [h .west, h .east, h .south, h .north]

theorem tick_eq (f : Counts) (p q : Site) :
    tick f p q = sum4 (fun d => sum4 fun e => f (move p d) (move q e)) := by
  unfold tick
  apply sum4_congr
  intro d
  rw [onSite_eq]
  apply sum4_congr
  intro e
  exact onSite_eq _ _

def apart (p q : Site) : Nat := if p = q then 0 else 1

/-- Number of histories with no meeting at any time from 0 through t. -/
def survival : Nat → Counts
  | 0 => apart
  | t + 1 => fun p q => if p = q then 0 else tick (survival t) p q

/-- Number of histories with distinct endpoints, allowing earlier meetings. -/
def snapshot : Nat → Counts
  | 0 => apart
  | t + 1 => tick (snapshot t)

def corners (f : Counts) : Nat := f (.lo, .lo) (.hi, .hi)

theorem initial_counts :
    corners (survival 0) = 1 ∧ corners (survival 1) = 16 ∧
    corners (survival 2) = 184 ∧ corners (survival 3) = 2304 :=
  by decide +kernel

theorem survival_three : 16 * corners (survival 3) = 9 * 16^3 := by
  rw [initial_counts.2.2.2]

theorem snapshot_counts :
    corners (snapshot 1) = 16 ∧ corners (snapshot 2) = 184 ∧
    corners (snapshot 3) = 3136 :=
  by decide +kernel

def productNumerator : Nat :=
  corners (snapshot 1) * corners (snapshot 2) * corners (snapshot 3)

def productDenominator : Nat := 16^1 * 16^2 * 16^3

theorem snapshot_product :
    2048 * productNumerator = 1127 * productDenominator := by
  unfold productNumerator
  rw [snapshot_counts.1, snapshot_counts.2.1, snapshot_counts.2.2]
  rfl

theorem product_too_small :
    productNumerator * 16^3 < corners (survival 3) * productDenominator := by
  unfold productNumerator
  rw [initial_counts.2.2.2, snapshot_counts.1, snapshot_counts.2.1, snapshot_counts.2.2]
  decide

/-! ## The integer recurrence for all times -/

private def middle : Coord → Bool
  | .mid => true
  | _ => false

/-- True on sites whose coordinate sum is even. -/
def evenSite (p : Site) : Bool := middle p.1 == middle p.2

theorem move_flips (p : Site) (d : Dir) : evenSite (move p d) = !evenSite p := by
  rcases p with ⟨x, y⟩
  cases x <;> cases y <;> cases d <;> rfl

private theorem recurrence_zero (p q : Site) :
    evenSite p = evenSite q →
    survival 4 p q + 320 * survival 0 p q = 144 * survival 2 p q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  cases x <;> cases y <;> cases u <;> cases v <;> decide +kernel

private theorem sum4_preserves (a b c : Dir → Nat)
    (h : ∀ d, a d + 320 * b d = 144 * c d) :
    sum4 a + 320 * sum4 b = 144 * sum4 c := by
  have combine {x y z u v w : Nat}
      (s : x + 320 * y = 144 * z) (t : u + 320 * v = 144 * w) :
      (x + u) + 320 * (y + v) = 144 * (z + w) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm, s, t]
  exact combine (combine (combine (h .west) (h .east)) (h .south)) (h .north)

private theorem survival_next (t : Nat) (p q : Site) (h : p ≠ q) :
    survival (t + 1) p q = tick (survival t) p q := by
  exact if_neg h

private theorem survival_diagonal (t : Nat) (p : Site) :
    survival (t + 1) p p = 0 := by
  exact if_pos rfl

/-- For same-color starts, the 16-way transition preserves the identity
checked at time zero. A meeting makes every subsequent count zero. -/
theorem recurrence (t : Nat) (p q : Site) (h : evenSite p = evenSite q) :
    survival (t + 4) p q + 320 * survival t p q =
      144 * survival (t + 2) p q := by
  induction t generalizing p q with
  | zero => exact recurrence_zero p q h
  | succ t ih =>
    by_cases heq : p = q
    · subst q
      rw [survival_diagonal (t + 4), survival_diagonal t, survival_diagonal (t + 2)]
    · rw [survival_next (t + 4) p q heq, survival_next t p q heq,
          survival_next (t + 2) p q heq]
      simp only [tick_eq]
      apply sum4_preserves
      intro d
      apply sum4_preserves
      intro e
      apply ih
      rw [move_flips, move_flips, h]

/-- Divide by 16^(t+4) to get S(t+4) + (5/1024) S(t) = (9/16) S(t+2). -/
theorem corner_recurrence (t : Nat) :
    corners (survival (t + 4)) + 320 * corners (survival t) =
      144 * corners (survival (t + 2)) :=
  recurrence t (.lo, .lo) (.hi, .hi) rfl

#print axioms initial_counts
#print axioms tick_eq
#print axioms survival_three
#print axioms snapshot_product
#print axioms product_too_small
#print axioms recurrence
#print axioms corner_recurrence

end Reflected.SmallGrid
