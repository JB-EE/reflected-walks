import UniformHits
import Early

/-!
# The concrete torus model for the density estimate

The matrix entry counts the ordered direction choices leading to the
destination. The two initial lifts and all intermediate states have the
same checkerboard color within each pair.
-/
noncomputable section
namespace Meeting.Torus
open ReflectedWalks.Images ReflectedWalks.UniformHits
abbrev State (n : ℕ) := {x : Start n // x ∈ starts n}
variable {n : ℕ}

def firstSite (x : State n) := x.val.1
def touch (x : State n) := meeting x.val = true
instance : DecidablePred (@touch n) := fun x => inferInstanceAs (Decidable (meeting x.val = true))

def graph (i : Sign) (z : Point n) : State n :=
  ⟨(z, reflect i z), by
    rw [starts_mem, sameColor, decide_eq_true_eq]
    exact (parity_reflect i z).symm⟩

def transition (x y : State n) : ℝ :=
  (((pairs dirs dirs).filter fun d => decide (move d x.val = y.val)).length : ℝ) / 16

def uniform (_x : State n) : ℝ := 1 / ((starts n).length : ℝ)

theorem graph_diag (i : Sign) (x : State n) :
    graph i (firstSite x) = x ↔ diagonal i x.val = true := by
  rw [diagonal, decide_eq_true_eq, Subtype.ext_iff]
  simp only [graph, firstSite, Prod.ext_iff, true_and]
  exact and_congr eq_comm eq_comm

theorem cover (x : State n) : touch x ↔ ∃ i, graph i (firstSite x) = x := by
  rw [touch, meeting_diagonals]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨_, (graph_diag _ x).mpr h⟩
    · exact ⟨_, (graph_diag _ x).mpr h⟩
    · exact ⟨_, (graph_diag _ x).mpr h⟩
    · exact ⟨_, (graph_diag _ x).mpr h⟩
  · rintro ⟨⟨i,j⟩, h⟩
    rw [graph_diag] at h
    cases i <;> cases j <;> tauto

def liftShift (i : Sign) (v : Point n) (x : State n) : State n :=
  ⟨shift i v x.val, (shift_preserves_start _ _ _).mpr x.property⟩

theorem bijective (i : Sign) (v : Point n) : Function.Bijective (liftShift i v) := by
  constructor
  · exact fun _ _ e => Subtype.ext (shift_cancel (congrArg Subtype.val e))
  · intro y
    obtain ⟨x, hx⟩ := shift_onto i v y.val
    have h : x ∈ starts n := (shift_preserves_start i v x).mp (hx.symm ▸ y.property)
    exact ⟨⟨x,h⟩, Subtype.ext hx⟩

theorem transition_shift (i : Sign) (v : Point n) (x y : State n) :
    transition (liftShift i v x) (liftShift i v y) = transition x y := by
  have cancel (a b : Start n) : shift i v a = shift i v b ↔ a = b :=
    ⟨shift_cancel, congrArg _⟩
  simp only [transition, liftShift, shift_step, cancel]

theorem lift_graph (i : Sign) (v z : Point n) :
    liftShift i v (graph i z) = graph i (translate v z) := by
  exact Subtype.ext (Prod.ext rfl (reflect_translate i v z).symm)

theorem transitive (i : Sign) (z z' : Point n) :
    ∃ e : State n ≃ State n, e (graph i z) = graph i z' ∧
      (∀ x, uniform (e x) = uniform x) ∧
      (∀ x y, transition (e x) (e y) = transition x y) ∧
      (∀ x, graph i (firstSite (e x)) = e x ↔ graph i (firstSite x) = x) := by
  obtain ⟨v,hv⟩ := translate_onto z z'
  refine ⟨Equiv.ofBijective _ (bijective i v), ?_, fun _ => rfl, transition_shift i v, ?_⟩
  · change liftShift i v (graph i z) = graph i z'
    rw [lift_graph, translate_comm, hv]
  · intro x
    rw [graph_diag, graph_diag]
    exact iff_of_eq (congrArg (fun b : Bool => b = true) (diagonal_shift i v x.val))

#print axioms cover
#print axioms transition_shift
#print axioms transitive
end Meeting.Torus
