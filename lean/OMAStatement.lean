import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
/-!
# The Left to Solve definitions for MathOverflow 281364

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0. See OMA-LICENSE.txt and OMA-NOTICE.txt.
Source https://github.com/lefttosolve2/open-math-agents/blob/8ce2a8367715788ee0dde34874763db6918ae64d/statements/mo-281364.lean
Original blob 6b7c71ef638043fb185ded6326058ba40ab03e77.

Changes for this companion by JB-EE with OpenAI Codex: narrowed the imports,
replaced the header, omitted the placeholder for main and added dependency
reports. The namespace and all definitions are verbatim.
-/
namespace OMA.S_mo_281364
abbrev Cell (n : ℕ) := Fin (n+2) × Fin (n+2)
abbrev Live (n : ℕ) := {p : Cell n × Cell n // p.1 ≠ p.2}
def inc {n : ℕ} (x : Fin (n+2)) : Fin (n+2) := if h : x.val+1 < n+2 then ⟨x.val+1,h⟩ else ⟨x.val-1,by omega⟩
def dec {n : ℕ} (x : Fin (n+2)) : Fin (n+2) := if x.val = 0 then ⟨1,by omega⟩ else ⟨x.val-1,by omega⟩
def move {n} (p : Cell n) (d : Bool × Bool) : Cell n := match d with
| (true,true) => (inc p.1,p.2)
| (true,false) => (dec p.1,p.2)
| (false,true) => (p.1,inc p.2)
| (false,false) => (p.1,dec p.2)
def P {n} (a b : Cell n) : ℚ := ∑ d : Bool × Bool, if move a d = b then 1/4 else 0
def Q (n) : Matrix (Live n) (Live n) ℚ := fun a b => P a.val.1 b.val.1 * P a.val.2 b.val.2
/-- Average the continuation probability over independent uniform choices, stopping at a meeting. -/
def survive {n} : ℕ → Cell n → Cell n → ℚ
| 0,a,b => if a=b then 0 else 1
| t+1,a,b => if a=b then 0 else ∑ d : Bool × Bool, ∑ e : Bool × Bool, survive t (move a d) (move b e) / 16
#print axioms survive
#print axioms Q
end OMA.S_mo_281364
