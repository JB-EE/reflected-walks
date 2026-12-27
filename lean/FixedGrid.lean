import FixedLimit
import GridPositive
import Lower
import ExactOne
noncomputable section
namespace Meeting.Six
open ReflectedWalks.Parity Finset Meeting.Four Meeting.Torus
variable {n : ℕ}
open Meeting.Three
variable (hn : 0 < n)

open Filter Topology Folding

/-- For any live ordered start on the grid the two parity subsequences
of strict survival divided by the Perron power have positive limits. -/
theorem fixed_grid (hn : 0 < n) (p : GridLive n) (l : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ =>
      iter gridQ (fun _ => 1) (2*k+l) p / root n ^ (2*k+l)) atTop (𝓝 c) := by
  by_cases h : n = 1
  · subst n
    refine ⟨1,one_pos,?_⟩
    refine (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).congr
      fun k => ?_
    rw [grid_one_power,root_one,div_self (by positivity)]
  obtain ⟨x,hx⟩ := onto hn p
  obtain ⟨c,hc⟩ := fixed_limit hn x l
  have heq (t : ℕ) : survival (pointLaw hn x) t = iter gridQ (fun _ => 1) t p := by
    rw [survival_iter]
    change iter Q live t x = _
    rw [pull_rows, pull_eq _ x p hx]
  simp only [heq] at hc
  refine ⟨c,?_,hc⟩
  obtain ⟨v,h0,hne,he⟩ := top_vector hn (root_spec hn).2.1
  obtain ⟨C,hC,hb⟩ := row_lower hn v h0 he p (grid_positive (by omega) h0 hne he p)
  exact hC.trans_le (ge_of_tendsto' hc (fun k => hb (2*k+l)))

#print axioms fixed_grid
end Meeting.Six
