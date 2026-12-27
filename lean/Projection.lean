import Images

/-!
# Folding the synchronous walk (Section 2)

A path of length t has weight 1 / 16^t. All sums below count attempted
directions with multiplicity, so that the comparison needs no division.
-/

namespace ReflectedWalks.Projection
open Images

inductive Dir where
  | west | east | south | north

abbrev Site := Nat × Nat

def inGrid (n : Nat) (p : Site) : Prop := p.1 ≤ n ∧ p.2 ≤ n

def prev {n : Nat} (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if i.val = 0 then 2 * n - 1 else i.val - 1, by split <;> omega⟩

def nextCoord {n : Nat} (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if i.val + 1 = 2 * n then 0 else i.val + 1, by split <;> omega⟩

def torusStep {n : Nat} (p : Point n) : Dir → Point n
  | .west  => (prev p.1, p.2)
  | .east  => (nextCoord p.1, p.2)
  | .south => (p.1, prev p.2)
  | .north => (p.1, nextCoord p.2)

/-- Decreasing at zero reverses the attempted step. -/
def dec (x : Nat) : Nat := if x = 0 then 1 else x - 1

/-- Increasing at n reverses the attempted step. -/
def inc (n x : Nat) : Nat := if x = n then x - 1 else x + 1

def bounce (n : Nat) (p : Site) : Dir → Site
  | .west  => (dec p.1, p.2)
  | .east  => (inc n p.1, p.2)
  | .south => (p.1, dec p.2)
  | .north => (p.1, inc n p.2)

theorem project_inGrid {n : Nat} (p : Point n) : inGrid n (project p) := by
  simp only [inGrid, project, fold]
  omega

theorem project_onto {n : Nat} (hn : 0 < n) (p : Site) (hp : inGrid n p) :
    ∃ a : Point n, project a = p := by
  obtain ⟨x,y⟩ := p
  change x ≤ n ∧ y ≤ n at hp
  refine ⟨(⟨x, by omega⟩, ⟨y, by omega⟩), ?_⟩
  simp only [project, fold, Prod.mk.injEq]
  omega

theorem bounce_inGrid {n : Nat} (hn : 0 < n) {p : Site} (hp : inGrid n p)
    (d : Dir) : inGrid n (bounce n p d) := by
  unfold inGrid at hp
  cases d <;> simp only [inGrid, bounce, dec, inc] <;> split <;> omega

/-- The two attempts agree in order on the lower half of the circle,
and agree in reverse order on the upper half. At a wall they coincide. -/
theorem fold_steps {n : Nat} (i : Fin (2 * n)) :
    let x := fold n i.val
    (fold n (prev i).val, fold n (nextCoord i).val) =
      if i.val ≤ n then (dec x, inc n x) else (inc n x, dec x) := by
  dsimp only
  split <;> apply Prod.ext
  all_goals simp only [prev, nextCoord, dec, inc, fold]
  all_goals repeat' split
  all_goals omega

private theorem fold_axis {n : Nat} (i : Fin (2 * n)) (f : Nat → Nat) :
    f (fold n (prev i).val) + f (fold n (nextCoord i).val) =
      f (dec (fold n i.val)) + f (inc n (fold n i.val)) := by
  have h := fold_steps i
  dsimp only at h
  split at h <;> obtain ⟨hl, hr⟩ := Prod.mk.inj h <;> rw [hl, hr]
  exact Nat.add_comm _ _

def sum4 (f : Dir → Nat) : Nat :=
  (f .west + f .east) + (f .south + f .north)

/-- Equality of one-step sums for every test function, including
indicators of individual sites. Both inward attempts are counted. -/
theorem fold_step_sum {n : Nat} (a : Point n) (f : Site → Nat) :
    sum4 (fun d => f (project (torusStep a d))) =
      sum4 (fun d => f (bounce n (project a) d)) := by
  unfold sum4
  congr 1
  · exact fold_axis a.1 (fun x => f (x, fold n a.2.val))
  · exact fold_axis a.2 (fun y => f (fold n a.1.val, y))

/-- The 16 ordered attempts of a simultaneous tick, before division by 16. -/
def tick {α : Type} (step : α → Dir → α) (f : α → α → Nat) (a b : α) : Nat :=
  sum4 fun d => sum4 fun e => f (step a d) (step b e)

theorem fold_tick {n : Nat} (a b : Point n) (f : Site → Site → Nat) :
    tick torusStep (fun x y => f (project x) (project y)) a b =
      tick (bounce n) f (project a) (project b) := by
  unfold tick
  refine Eq.trans ?_ (fold_step_sum a (fun p => sum4 fun e => f p (bounce n (project b) e)))
  apply congrArg sum4
  funext d
  exact fold_step_sum b (f (project (torusStep a d)))

/-- Count paths avoiding every meeting, including at time zero and at t.
The endpoint weight f permits restricting to any terminal event. -/
def killed {α : Type} (step : α → Dir → α) (view : α → Site)
    (f : Site → Site → Nat) : Nat → α → α → Nat
  | 0, a, b => if view a = view b then 0 else f (view a) (view b)
  | t + 1, a, b => if view a = view b then 0 else tick step (killed step view f t) a b

theorem fold_killed {n : Nat} (f : Site → Site → Nat) (t : Nat) (a b : Point n) :
    killed torusStep project f t a b =
      killed (bounce n) id f t (project a) (project b) := by
  induction t generalizing a b with
  | zero => rfl
  | succ t ih =>
    have h : killed (torusStep (n := n)) project f t =
        fun x y => killed (bounce n) id f t (project x) (project y) :=
      funext fun x => funext fun y => ih x y
    simp only [killed, h, fold_tick, id_eq]

/-- Equality of survival row sums after multiplying both sides by 16^t. -/
theorem survival_rows {n : Nat} (t : Nat) (a b : Point n) :
    killed torusStep project (fun _ _ => 1) t a b =
      killed (bounce n) id (fun _ _ => 1) t (project a) (project b) :=
  fold_killed _ _ _ _

/-! ## Checkerboard classes -/

def color (p : Site) : Nat := (p.1 + p.2) % 2

theorem project_color {n : Nat} (a : Point n) :
    color (project a) = (a.1.val + a.2.val) % 2 := by
  simp only [color, project, fold]
  omega

theorem bounce_color {n : Nat} (hn : 0 < n) (p : Site) (d : Dir) :
    color (bounce n p d) = 1 - color p := by
  cases d <;> simp only [color, bounce, dec, inc] <;> split <;> omega

theorem same_color_step {n : Nat} (hn : 0 < n) (p q : Site) (d e : Dir) :
    color (bounce n p d) = color (bounce n q e) ↔ color p = color q := by
  rw [bounce_color hn, bounce_color hn]
  unfold color
  omega

/-- Every direction history survives if the initial colors differ. -/
theorem opposite_survival {n : Nat} (hn : 0 < n) (t : Nat) (p q : Site)
    (hc : color p ≠ color q) :
    killed (bounce n) id (fun _ _ => 1) t p q = 16 ^ t := by
  induction t generalizing p q with
  | zero =>
    have hpq : p ≠ q := fun h => hc (congrArg color h)
    simp [killed, hpq]
  | succ t ih =>
    have hpq : p ≠ q := fun h => hc (congrArg color h)
    have h (d e : Dir) := ih (bounce n p d) (bounce n q e)
      (fun he => hc ((same_color_step hn p q d e).mp he))
    simp only [killed, id_eq, if_neg hpq, tick, sum4, h, Nat.pow_succ]
    omega

/-- The sets of live, same-color survival counts agree, so the two
chains have the same largest survival row sum at each time. -/
theorem live_row_values {n : Nat} (hn : 0 < n) (t k : Nat) :
    (∃ a b : Point n, project a ≠ project b ∧
      (a.1.val + a.2.val) % 2 = (b.1.val + b.2.val) % 2 ∧
      killed torusStep project (fun _ _ => 1) t a b = k) ↔
    (∃ p q : Site, inGrid n p ∧ inGrid n q ∧ p ≠ q ∧ color p = color q ∧
      killed (bounce n) id (fun _ _ => 1) t p q = k) := by
  constructor
  · rintro ⟨a, b, hne, hc, hk⟩
    refine ⟨project a, project b, project_inGrid a, project_inGrid b, hne, ?_, ?_⟩
    · rw [project_color, project_color, hc]
    · rw [← survival_rows, hk]
  · rintro ⟨p, q, hp, hq, hne, hc, hk⟩
    obtain ⟨a, rfl⟩ := project_onto hn p hp
    obtain ⟨b, rfl⟩ := project_onto hn q hq
    refine ⟨a, b, hne, ?_, ?_⟩
    · rw [← project_color a, ← project_color b, hc]
    · rw [survival_rows, hk]

#print axioms project_onto
#print axioms bounce_inGrid
#print axioms fold_steps
#print axioms fold_step_sum
#print axioms fold_tick
#print axioms fold_killed
#print axioms survival_rows
#print axioms project_color
#print axioms same_color_step
#print axioms opposite_survival
#print axioms live_row_values

end ReflectedWalks.Projection
