import VarGrid

/-!
# Connectivity and positivity on the live grid

To move one token and restore the other, group adjacent steps in pairs.
Deleting the fixed vertex leaves a connected grid, since a row and a
column missing that vertex form a cross accessible from every other site.
A spare site allows the two tokens to exchange positions.
-/

noncomputable section
namespace Meeting.Six
open Finset ReflectedWalks.Projection ReflectedWalks.Parity
variable {n : ℕ}

namespace GridPaths

private def Edge (n : ℕ) (a b : Site) : Prop := inGrid n a ∧ inGrid n b ∧
  (((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2) ∨
   ((a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1))

private theorem Edge.rev {a b : Site} (h : Edge n a b) : Edge n b a := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨h₁.symm,h₂.symm⟩
  · exact Or.inr ⟨h₁.symm,h₂.symm⟩

private theorem Edge.attempt {a b : Site} (h : Edge n a b) :
    ∃ d, bounce n a d = b := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  simp only [Edge, inGrid] at h
  rcases h with ⟨⟨hi,hj⟩,⟨hk,hl⟩,⟨h|h,he⟩|⟨h|h,he⟩⟩
  · use Dir.east
    simp only [bounce, inc, Prod.mk.injEq]
    split <;> omega
  · use Dir.west
    simp only [bounce, dec, Prod.mk.injEq]
    split <;> omega
  · use Dir.north
    simp only [bounce, inc, Prod.mk.injEq]
    split <;> omega
  · use Dir.south
    simp only [bounce, dec, Prod.mk.injEq]
    split <;> omega

private theorem Edge.flip {a b : Site} (h : Edge n a b) :
    color b = 1 - color a := by
  have h' := h.2.2
  unfold color
  omega

private theorem other (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    ∃ j ≤ n, j ≠ i ∧ (i + 1 = j ∨ j + 1 = i) := by
  by_cases h : i = 0
  · exact ⟨1, by omega, by omega, by omega⟩
  · exact ⟨i-1, by omega, by omega, by omega⟩

private theorem neighbor (hn : 0 < n) {a : Site} (ha : inGrid n a) (c : Site) :
    ∃ b, Edge n a b ∧ b ≠ c := by
  by_cases h : a.1 = c.1
  · obtain ⟨i,hi,hne,he⟩ := other hn ha.1
    exact ⟨(i,a.2), ⟨ha, ⟨hi, ha.2⟩, Or.inl ⟨he,rfl⟩⟩,
      fun e => hne ((congrArg Prod.fst e).trans h.symm)⟩
  · obtain ⟨j,hj,_,he⟩ := other hn ha.2
    exact ⟨(a.1,j), ⟨ha, ⟨ha.1, hj⟩, Or.inr ⟨he,rfl⟩⟩,
      fun e => by have he := congrArg Prod.fst e; exact h he⟩

private theorem line (P : ℕ → Prop) (step : ∀ i, i < n → (P i ↔ P (i+1)))
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : P i ↔ P j := by
  have h (k : ℕ) (hk : k ≤ n) : P 0 ↔ P k := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (step k hk)
  exact (h i hi).symm.trans (h j hj)

private theorem punctured (hn : 0 < n) {b : Site} (hb : inGrid n b)
    (P : Site → Prop)
    (step : ∀ {x y}, Edge n x y → y ≠ b → P x → P y)
    {a c : Site} (ha : inGrid n a) (hc : inGrid n c) (hab : a ≠ b) (hcb : c ≠ b) :
    P a → P c := by
  have row {i j k : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (h : k ≠ b.2) :
      P (i,k) ↔ P (j,k) := by
    refine line (fun u => P (u,k)) ?_ hi hj
    intro u hu
    have e : Edge n (u,k) (u+1,k) :=
      ⟨⟨hu.le,hk⟩,⟨hu,hk⟩,Or.inl ⟨Or.inl rfl,rfl⟩⟩
    exact ⟨step e (fun eq => h (congrArg Prod.snd eq)),
      step e.rev (fun eq => h (congrArg Prod.snd eq))⟩
  have col {i j k : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (h : k ≠ b.1) :
      P (k,i) ↔ P (k,j) := by
    refine line (fun u => P (k,u)) ?_ hi hj
    intro u hu
    have e : Edge n (k,u) (k,u+1) :=
      ⟨⟨hk,hu.le⟩,⟨hk,hu⟩,Or.inr ⟨Or.inl rfl,rfl⟩⟩
    exact ⟨step e (fun eq => h (congrArg Prod.fst eq)),
      step e.rev (fun eq => h (congrArg Prod.fst eq))⟩
  obtain ⟨i,hi,hi',_⟩ := other hn hb.1
  obtain ⟨j,hj,hj',_⟩ := other hn hb.2
  have cross (x : Site) (hx : inGrid n x) (hne : x ≠ b) : P x ↔ P (i,j) := by
    by_cases he : x.1 = b.1
    · have hv : x.2 ≠ b.2 := fun h => hne (Prod.ext he h)
      exact (row hx.1 hi hx.2 hv).trans (col hx.2 hj hi hi')
    · exact (col hx.2 hj hx.1 he).trans (row hx.1 hi hj hj')
  exact ((cross a ha hab).trans (cross c hc hcb).symm).mp

private structure Closed (n : ℕ) (Z : Site → Site → Prop) : Prop where
  live : ∀ {a b}, Z a b → inGrid n a ∧ inGrid n b ∧ a ≠ b ∧ color a = color b
  step : ∀ {a b c d}, Z a b → Edge n a c → Edge n b d → c ≠ d → Z c d

variable {Z : Site → Site → Prop}

private theorem Closed.swap (h : Closed n Z) : Closed n (fun a b => Z b a) where
  live hab := by
    obtain ⟨ha,hb,hne,hc⟩ := h.live hab
    exact ⟨hb,ha,hne.symm,hc.symm⟩
  step hab he hf hne := h.step hab hf he hne.symm

/-- Extend the accessible set to the intermediate sites of two-step moves.
Closure of this larger set under single steps suffices on a punctured grid. -/
private theorem slide (hn : 0 < n) (h : Closed n Z) {a b c : Site} (hab : Z a b)
    (hc : inGrid n c) (hne : c ≠ b) (hcol : color c = color b) : Z c b := by
  obtain ⟨ha,hb,hab',_⟩ := h.live hab
  let P := fun x => Z x b ∨ ∃ y, Z y b ∧ Edge n y x
  have step : ∀ {x y}, Edge n x y → y ≠ b → P x → P y := by
    rintro x y e hy (hx | ⟨z,hz,ez⟩)
    · exact Or.inr ⟨x,hx,e⟩
    obtain ⟨w,ew,hw⟩ := neighbor hn hb x
    exact Or.inl (h.step (h.step hz ez ew hw.symm) e ew.rev hy)
  rcases punctured hn hb P step ha hc hab' hne (Or.inl hab) with hz | ⟨y,hy,e⟩
  · exact hz
  · have he := e.flip
    rw [(h.live hy).2.2.2,hcol] at he
    omega

private theorem spare (hn : 2 ≤ n) (b d : Site) :
    ∃ t, inGrid n t ∧ t ≠ b ∧ t ≠ d ∧ color t = color b := by
  have h : ∃ j ≤ 2, j ≠ b.2 ∧ j ≠ d.2 := by
    by_contra h
    push_neg at h
    have h₀ := h 0 (by decide)
    have h₁ := h 1 (by decide)
    have h₂ := h 2 (by decide)
    omega
  obtain ⟨j,hj,hb,hd⟩ := h
  refine ⟨((color b + j) % 2, j), ⟨by omega, by omega⟩,
    fun e => hb (congrArg Prod.snd e), fun e => hd (congrArg Prod.snd e), ?_⟩
  simp only [color]
  omega

private theorem same (hn : 2 ≤ n) (h : Closed n Z) {a b c d : Site} (hab : Z a b)
    (hc : inGrid n c) (hd : inGrid n d) (hne : c ≠ d) (hcol : color c = color d)
    (he : color d = color b) : Z c d := by
  obtain ⟨t,ht,htb,htd,htc⟩ := spare hn b d
  have hn' : 0 < n := by omega
  have htb' := slide hn' h hab ht htb htc
  have htd' := slide hn' h.swap htb' hd htd.symm (he.trans htc.symm)
  exact slide hn' h htd' hc hne hcol

private theorem connected (hn : 2 ≤ n) (h : Closed n Z) {a b c d : Site} (hab : Z a b)
    (hc : inGrid n c) (hd : inGrid n d) (hne : c ≠ d) (hcol : color c = color d) :
    Z c d := by
  by_cases he : color d = color b
  · exact same hn h hab hc hd hne hcol he
  obtain ⟨ha,hb,_⟩ := h.live hab
  have hn' : 0 < n := by omega
  obtain ⟨x,ex,_⟩ := neighbor hn' ha b
  obtain ⟨y,ey,hy⟩ := neighbor hn' hb x
  apply same hn h (h.step hab ex ey hy.symm) hc hd hne hcol
  rw [ey.flip]
  unfold color at he ⊢
  omega

private theorem sum4_pos (d : Dir) {g : Dir → ℕ} (h : 0 < g d) : 0 < sum4 g := by
  unfold sum4
  cases d <;> omega

private theorem entry_pos (x y : GridLive n) (e : Edge n x.val.1 y.val.1)
    (f : Edge n x.val.2 y.val.2) : 0 < gridQ x y := by
  obtain ⟨d,hd⟩ := e.attempt
  obtain ⟨k,hk⟩ := f.attempt
  unfold gridQ tick
  apply div_pos _ (by norm_num)
  apply Nat.cast_pos.mpr
  apply sum4_pos d
  apply sum4_pos k
  simp [hd, hk, gridTarget]

end GridPaths
open GridPaths

/-- Any property preserved along positive entries of the live transition
matrix propagates from a single live pair to every other live pair. -/
theorem grid_connected (hn : 2 ≤ n) {P : GridLive n → Prop}
    (step : ∀ x y, P x → 0 < gridQ x y → P y) (x y : GridLive n) (hx : P x) :
    P y := by
  let Z := fun a b => ∃ p : GridLive n, p.val.1 = a ∧ p.val.2 = b ∧ P p
  have h : Closed n Z := by
    constructor
    · rintro _ _ ⟨p,rfl,rfl,_⟩
      exact p.property
    · rintro _ _ c d ⟨p,rfl,rfl,hp⟩ e f hne
      have hcol : color c = color d := by rw [e.flip, f.flip, p.property.2.2.2]
      let q : GridLive n := ⟨(c,d), e.2.1, f.2.1, hne, hcol⟩
      exact ⟨q,rfl,rfl,step p q hp (entry_pos p q e f)⟩
  have hz : Z x.val.1 x.val.2 := ⟨x,rfl,rfl,hx⟩
  obtain ⟨p,h₁,h₂,hp⟩ := connected hn h hz y.property.1 y.property.2.1
    y.property.2.2.1 y.property.2.2.2
  exact (show p = y from Subtype.ext (Prod.ext h₁ h₂)) ▸ hp

/-- Every nonzero nonnegative right eigenvector on the live grid is
strictly positive at each ordered pair, regardless of its eigenvalue. -/
theorem grid_positive (hn : 2 ≤ n) {r : ℝ} {f : GridLive n → ℝ}
    (hp : ∀ x, 0 ≤ f x) (hne : ∃ x, f x ≠ 0)
    (he : ∀ x, act gridQ f x = r * f x) (x : GridLive n) : 0 < f x := by
  have step (a b : GridLive n) (ha : f a = 0) (hab : 0 < gridQ a b) : f b = 0 := by
    have h : gridQ a b * f b ≤ act gridQ f a :=
      single_le_sum (f := fun j => gridQ a j * f j)
        (fun j _ => mul_nonneg (gridQ_nonneg a j) (hp j)) (mem_univ b)
    rw [he a, ha, mul_zero] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h hab) (hp b)
  obtain ⟨y,hy⟩ := hne
  exact lt_of_le_of_ne (hp x) fun h =>
    hy (grid_connected hn (P := fun p => f p = 0) step x y h.symm)

#print axioms grid_connected
#print axioms grid_positive
end Meeting.Six
