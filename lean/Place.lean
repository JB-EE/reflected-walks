import PlaceWindow
import PlaceIntegral

/-!
# Where the walkers meet

The first-meeting estimate is uniform over all tests that are
one-Lipschitz in the sum of the two coordinate distances. In particular
it applies to the Euclidean one-Lipschitz tests in Section 5.
-/

noncomputable section
namespace Meeting.Place
open ReflectedWalks.Images Meeting.Four Meeting.Torus
variable {n : ℕ} {f : ℝ → ℝ → ℝ}

def Bounded (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |f x y| ≤ 1

theorem Bounded.eval_abs (hb : Bounded f) (a : Point n) : |eval f a| ≤ 1 :=
  hb _ (coord_mem a.1) _ (coord_mem a.2)

theorem Bounded.integral_abs (hb : Bounded f) : |integral f| ≤ 1 := by
  have h (g : ℝ → ℝ) (hg : ∀ x ∈ Set.Icc (0:ℝ) 1, |g x| ≤ 1) :
      |∫ x in (0:ℝ)..1, g x| ≤ 1 := by
    have err : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖g x‖ ≤ 1 := by
      rw [Set.uIoc_of_le zero_le_one]
      intro x hx
      rw [Real.norm_eq_abs]
      exact hg x (Set.Ioc_subset_Icc_self hx)
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := g) err
  exact h _ (fun x hx => h _ (hb x hx))

theorem lip_of_euclidean (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
    |f x y - f u v| ≤ Real.sqrt ((x-u)^2 + (y-v)^2)) : Lip f := by
  intro x hx y hy u hu v hv
  refine (hf x hx y hy u hu v hv).trans ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, sq_abs, sq_abs]
  linarith only [show 0 ≤ 2 * |x-u| * |y-v| by positivity]

def placeC := gridC + 1

theorem placeC_pos : 0 < placeC := add_pos gridC_pos zero_lt_one

/-- Section 5, equation (place), for both starts, including time-zero contacts. -/
theorem place (hn : 1 < n) (hf : Lip f) :
    |avg (stationaryLaw (show 0 < n by omega)).w (fun x => eval f (firstSite x)) - integral f| ≤
      placeC / Real.log n ∧
    |avg (cornersLaw (show 0 < n by omega)).w (fun x => eval f (firstSite x)) - integral f| ≤
      placeC / Real.log n := by
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_pos hp
  have hlo : Real.log n ≤ n :=
    (Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < n)).trans (by linarith)
  have h := (grid_error (by omega : 0 < n) hf).trans (one_div_le_one_div_of_le hlog hlo)
  have lift (x : ℝ) (hx : |x - grid n f| ≤ gridC / Real.log n) :
      |x - integral f| ≤ placeC / Real.log n := by
    rw [placeC, add_div]
    exact (abs_sub_le x _ _).trans (add_le_add hx h)
  obtain ⟨u,v⟩ := place_grid hn hf
  exact ⟨lift _ u, lift _ v⟩

#print axioms Bounded.eval_abs
#print axioms Bounded.integral_abs
#print axioms lip_of_euclidean
#print axioms placeC_pos
#print axioms place
end Meeting.Place
