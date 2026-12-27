import SmallGrid
import Projection

/-!
# The three-by-three grid as the n = 2 instance of the general walk

The concrete coordinates, moves, and tests for a meeting in SmallGrid
give the same counts as the general killed transition at every time.
-/

namespace ReflectedWalks.Bridge
open Reflected Projection

def coord : SmallGrid.Coord → Nat
  | .lo  => 0
  | .mid => 1
  | .hi  => 2

def site (p : SmallGrid.Site) : Site := (coord p.1, coord p.2)

def direction : SmallGrid.Dir → Dir
  | .west  => .west
  | .east  => .east
  | .south => .south
  | .north => .north

private theorem coord_eq (x y : SmallGrid.Coord) : coord x = coord y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem site_eq (p q : SmallGrid.Site) : site p = site q ↔ p = q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  simp only [site, Prod.mk.injEq, coord_eq]

private theorem coord_onto (i : Nat) (h : i ≤ 2) : ∃ x, coord x = i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨.lo, rfl⟩
  · exact ⟨.mid, rfl⟩
  · exact ⟨.hi, rfl⟩

theorem site_range (p : Site) : (∃ a, site a = p) ↔ inGrid 2 p := by
  constructor
  · rintro ⟨⟨x,y⟩, rfl⟩
    unfold inGrid
    cases x <;> cases y <;> decide
  · intro h
    obtain ⟨x,hx⟩ := coord_onto _ h.1
    obtain ⟨y,hy⟩ := coord_onto _ h.2
    exact ⟨(x,y), Prod.ext hx hy⟩

theorem move_eq (p : SmallGrid.Site) (d : SmallGrid.Dir) :
    site (SmallGrid.move p d) = bounce 2 (site p) (direction d) := by
  obtain ⟨x,y⟩ := p
  cases d <;> cases x <;> cases y <;> rfl

private theorem sum_eq {f : SmallGrid.Dir → Nat} {g : Dir → Nat}
    (h : ∀ d, f d = g (direction d)) : SmallGrid.sum4 f = sum4 g := by
  unfold SmallGrid.sum4 sum4
  rw [h .west, h .east, h .south, h .north, Nat.add_assoc]
  rfl

theorem tick_eq {f : SmallGrid.Counts} {g : Site → Site → Nat}
    (h : ∀ p q, f p q = g (site p) (site q)) (p q : SmallGrid.Site) :
    SmallGrid.tick f p q = tick (bounce 2) g (site p) (site q) := by
  rw [SmallGrid.tick_eq]
  unfold tick
  apply sum_eq
  intro d
  apply sum_eq
  intro e
  rw [h, move_eq, move_eq]

/-- Agreement for every ordered pair of starting sites, including time-zero meetings. -/
theorem survival_eq (t : Nat) (p q : SmallGrid.Site) :
    SmallGrid.survival t p q = killed (bounce 2) id (fun _ _ => 1) t (site p) (site q) := by
  induction t generalizing p q with
  | zero => simp only [SmallGrid.survival, SmallGrid.apart, killed, id_eq, site_eq]
  | succ t ih =>
    simp only [SmallGrid.survival, killed, id_eq, site_eq, tick_eq ih]

/-- The corner count in the general grid model. -/
def cornerCount (t : Nat) : Nat :=
  killed (bounce 2) id (fun _ _ => 1) t (0,0) (2,2)

theorem corners_eq (t : Nat) :
    SmallGrid.corners (SmallGrid.survival t) = cornerCount t :=
  survival_eq t (.lo,.lo) (.hi,.hi)

theorem torus_corners_eq (t : Nat) :
    killed (torusStep (n := 2)) Images.project (fun _ _ => 1) t (0,0) (2,2) =
      SmallGrid.corners (SmallGrid.survival t) := by
  rw [survival_rows, corners_eq]
  rfl

theorem corner_survival_three : 16 * cornerCount 3 = 9 * 16^3 := by
  rw [← corners_eq]
  exact SmallGrid.survival_three

theorem corner_recurrence (t : Nat) :
    cornerCount (t + 4) + 320 * cornerCount t = 144 * cornerCount (t + 2) := by
  simp only [← corners_eq]
  exact SmallGrid.corner_recurrence t

#print axioms site_range
#print axioms move_eq
#print axioms tick_eq
#print axioms survival_eq
#print axioms corners_eq
#print axioms torus_corners_eq
#print axioms corner_survival_three
#print axioms corner_recurrence

end ReflectedWalks.Bridge
