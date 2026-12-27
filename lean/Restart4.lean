import Mod4Tilt
import FreqBound

/-!
# The walk restarted at a signed image

The real Fourier expansion makes each coordinate reflection invisible
to the walk started at zero. Translation then identifies the product
of the two restarted kernels as a convolution over the signed target.
-/
noncomputable section
namespace Meeting.Four
open Meeting.Torus ReflectedWalks.Images ReflectedWalks.UniformHits
open scoped Real
variable {n : ℕ}

private def mirror4 (i : Fin (2*n)) : Fin (2*n) :=
  ⟨ReflectedWalks.Images.flip n i.val, flip_lt i.isLt⟩

private theorem mirror4_twice (i : Fin (2*n)) : mirror4 (mirror4 i) = i := by
  apply Fin.ext
  simp only [mirror4, ReflectedWalks.Images.flip]
  split_ifs <;> omega

private theorem mirror4_freq (i : Fin (2*n)) : freq (mirror4 i) = freq i := by
  simp only [mirror4, ReflectedWalks.Images.flip, freq]
  split <;> omega

private theorem reflect4_involutive (s : Sign) :
    Function.Involutive (reflect (n := n) s) := by
  intro z
  obtain ⟨i,j⟩ := s
  cases i <;> cases j
  · rfl
  · exact Prod.ext rfl (mirror4_twice z.2)
  · exact Prod.ext (mirror4_twice z.1) rfl
  · exact Prod.ext (mirror4_twice z.1) (mirror4_twice z.2)

variable [NeZero (2*n)]

private theorem axis4_zero (k z : Fin (2*n)) :
    axis k 0 z = (char1 k z).re := by
  rw [axis, char1_exp, Complex.exp_ofReal_mul_I_re, Fin.val_zero,
    Nat.cast_zero, zero_sub, mul_neg, Real.cos_neg, Torus.freq]
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := k.isLt; omega)
  congr 1
  push_cast
  field_simp
  ring

private theorem single4_unsigned (t : ℕ) (x y : Point n)
    (hx : freq x.1 = freq y.1) (hy : freq x.2 = freq y.2) :
    single t 0 x = single t 0 y := by
  rw [single_fourier, single_fourier]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  simp only [Torus.wave, Prod.fst_zero, Prod.snd_zero, axis4_zero, real_char, hx, hy]

private theorem reflect4_single (t : ℕ) (s : Sign) (z : Point n) :
    single t 0 (reflect s z) = single t 0 z := by
  obtain ⟨i,j⟩ := s
  apply single4_unsigned
  · cases i
    · rfl
    · exact mirror4_freq _
  · cases j
    · rfl
    · exact mirror4_freq _

/-- Both coordinates of the displacement may be folded independently. -/
theorem folded_single (t : ℕ) (a b : Point n) :
    single t a b = single t 0 (low (a.1-b.1), low (a.2-b.2)) := by
  have e (i : Fin (2*n)) : freq i = freq (low i) := by
    simp only [low, freq]
    omega
  rw [single_symm, single_sub]
  exact single4_unsigned t _ _ (e _) (e _)

/-- The contact probability for one sign after a restart is the ordinary
walk probability of reaching the signed image after twice as many steps. -/
theorem restart (t : ℕ) (a b : Point n) (s : Sign) :
    ∑ z, single t 0 z * single t b (reflect s (translate a z)) =
      single (2*t) b (reflect s a) := by
  rw [two_mul t, single_convolution]
  have perm : Function.Bijective (fun z => reflect s (translate a z)) :=
    (reflect4_involutive s).bijective.comp
      (show Function.Bijective (translate a) from
        ⟨fun _ _ h => translate_cancel h, translate_onto a⟩)
  refine Fintype.sum_bijective _ perm _ _ (fun z => ?_)
  rw [mul_comm, single_symm t (reflect s (translate a z)) (reflect s a),
    single_sub t (reflect s a), reflect_translate, translate_add_fin, add_sub_cancel_right,
    reflect4_single]

#print axioms folded_single
#print axioms restart
end Meeting.Four
