import OMAStatement
import ReflectedWalk

/-!
# The actual Left to Solve survival recursion
In the upstream statement r counts the number of sites minus two.
Here n counts edges, so n = r+1. No upstream theorem is assumed.
-/
noncomputable section
namespace OMA.S_mo_281364
open ReflectedWalks.Projection ReflectedWalks.Parity Meeting.Six
open Filter Topology
variable {r : ℕ}

def site (a : Cell r) : Site := (a.1.val, a.2.val)

private theorem site_eq (a b : Cell r) : site a = site b ↔ a = b := by
  simp only [site, Prod.mk.injEq, ← Fin.ext_iff, Prod.ext_iff]

def direction : Bool × Bool → Dir
  | (true,true) => .east
  | (true,false) => .west
  | (false,true) => .north
  | (false,false) => .south

theorem move_eq (a : Cell r) (d : Bool × Bool) :
    site (move a d) = bounce (r+1) (site a) (direction d) := by
  obtain ⟨x,y⟩ := a
  obtain ⟨i,j⟩ := d
  cases i <;> cases j <;>
    simp only [move,site,direction,bounce,inc,dec,ReflectedWalks.Projection.inc,
      ReflectedWalks.Projection.dec, Prod.mk.injEq] <;> split_ifs <;> simp <;> omega

private theorem two (g : Bool → ℝ) : ∑ i, g i = g true + g false := by
  have h : (Finset.univ : Finset Bool) = {true,false} := by decide
  simp [h]

private theorem tick_count (f : Site → Site → ℕ) (a b : Cell r) :
    (∑ d : Bool × Bool, ∑ e : Bool × Bool, (f (site (move a d)) (site (move b e)) : ℝ)) =
      (tick (bounce (r+1)) f (site a) (site b) : ℝ) := by
  simp only [move_eq, Fintype.sum_prod_type, two, direction, tick, sum4, Nat.cast_add]
  ac_rfl

/-- Exact equality at every time and every start, including an initial meeting. -/
theorem survival_count (t : ℕ) (a b : Cell r) :
    (survive t a b : ℝ) =
      (killed (bounce (r+1)) id (fun _ _ => 1) t (site a) (site b) : ℝ) / 16^t := by
  induction t generalizing a b with
  | zero =>
    simp only [survive,killed,id_eq,site_eq,pow_zero,div_one]
    split <;> simp
  | succ t ih =>
    simp only [survive, killed, id_eq, site_eq]
    split
    · simp
    · simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat, ih, ← Finset.sum_div]
      rw [tick_count, pow_succ, div_mul_eq_div_div]


/-- The upstream clock is unchanged. Both coordinates start at opposite ends. -/
def low (r : ℕ) : Cell r := (0,0)
def high (r : ℕ) : Cell r := (⟨r+1, by omega⟩,⟨r+1, by omega⟩)

theorem from_corners (r t : ℕ) :
    (survive t (low r) (high r) : ℝ) = S (r+1) t := by
  rw [survival_count, s_actual (Nat.succ_pos r),
    Meeting.Three.survival_corners_folded (Nat.succ_pos r)]
  rfl

/-- Starting on different colors prevents all contacts. -/
theorem opposite (a b : Cell r)
    (hc : (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 1) (t : ℕ) :
    survive t a b = 1 := by
  have h : color (site a) ≠ color (site b) := by
    unfold color site
    dsimp only
    omega
  have e := survival_count t a b
  rw [opposite_survival (Nat.succ_pos r) _ _ _ h, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity)] at e
  exact_mod_cast e

/-- Exact decay at each parity, for every distinct same-color pair.
The single number λ is common to all starts for a given grid. -/
theorem fixed_decay (r : ℕ) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsRadius (gridQ (n := r+1)) lam ∧
    ∀ a b : Cell r, a ≠ b →
      (a.1.val + a.2.val + b.1.val + b.2.val) % 2 = 0 →
      ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧
        Tendsto (fun k : ℕ => (survive (2*k+j) a b : ℝ) / lam^(2*k+j)) atTop (𝓝 c) := by
  obtain ⟨hr,_,hp,hl,_⟩ := root_spec (Nat.succ_pos r)
  refine ⟨root (r+1), hp, hl, hr, ?_⟩
  intro a b hab hc j
  have ha (z : Cell r) : inGrid (r+1) (site z) :=
    ⟨Nat.le_of_lt_succ z.1.isLt, Nat.le_of_lt_succ z.2.isLt⟩
  have hcol : color (site a) = color (site b) := by
    unfold color site
    dsimp only
    omega
  let p : GridLive (r+1) := ⟨(site a,site b), ha a, ha b, mt (site_eq a b).mp hab, hcol⟩
  obtain ⟨c,hc',h⟩ := fixed_grid (Nat.succ_pos r) p j
  refine ⟨c,hc',h.congr' (Eventually.of_forall fun k => ?_)⟩
  dsimp only
  rw [grid_rows (Nat.succ_pos r), survival_count]

/-- In particular the probability in the question has an exponential envelope
at each of its two parities. The input is an arbitrary grid with r+2 sites. -/
theorem corners_decay (r : ℕ) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun k : ℕ => (survive (2*k+j) (low r) (high r) : ℝ) / lam^(2*k+j))
        atTop (𝓝 c) := by
  obtain ⟨lam,hp,hl,_,h⟩ := fixed_decay r
  refine ⟨lam,hp,hl,h (low r) (high r) ?_ ?_⟩
  · intro he
    have e := congrArg (fun a : Cell r => a.1.val) he
    change 0 = r+1 at e
    omega
  · change (0+0+(r+1)+(r+1)) % 2 = 0
    omega

/-- First correction on the growing-grid clock, in the upstream survival function. -/
theorem growing_decay {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      |(survive (clock u (r+1)) (low r) (high r) : ℝ) -
        Real.exp (-u) * (1 + (2 * Real.log 2 + Real.pi * Meeting.Result.intercept * u) /
          Real.log (r+1 : ℕ))| ≤ C / (Real.log (r+1 : ℕ))^2 := by
  obtain ⟨C,hC,h⟩ := Meeting.Result.intrinsic_main.2 u hu
  refine ⟨C,hC,?_⟩
  have hlim : Tendsto (fun r : ℕ => r+1) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ r) tendsto_id
  filter_upwards [hlim.eventually h] with r hr
  rw [from_corners]
  exact hr

#check fixed_decay
#check corners_decay
#check growing_decay
#print axioms from_corners
#print axioms opposite
#print axioms fixed_decay
#print axioms corners_decay
#print axioms growing_decay

#print axioms move_eq
#print axioms survival_count
end OMA.S_mo_281364
