import SectionFour

/-!
# Exact stopping and the two starting laws

The unrestricted pair kernel gives the four contact probabilities
with multiplicity. Summing their centered values yields the potential.
The flow of first arrivals then evaluates the stopped potential directly.
-/

noncomputable section
namespace Meeting.Three
open Finset ReflectedWalks.Images ReflectedWalks.UniformHits
open ReflectedWalks.Parity Meeting.Torus Meeting.Four

/-! ## The Green equation on the even subgroup -/

section
variable {n : ℕ}

/-- H, the torus sites with even coordinate sum. -/
def evenSites (n : ℕ) : Finset (Point n) := univ.filter fun x => parity x = 0

theorem even_mass (t : ℕ) (x : Point n) (hx : parity x = 0) :
    ∑ z ∈ evenSites n, single (2*t) x z = 1 := by
  refine (sum_subset (subset_univ _) ?_).trans (single_mass _ _)
  intro y _ hy
  apply forbidden_parity
  simp only [evenSites, mem_filter, mem_univ, true_and] at hy
  omega

variable [NeZero (2*n)]

def greenAt (x : Point n) := green n (Four.freq x.1) (Four.freq x.2)

/-- The series over H sums to zero. Its constant term in time, necessarily
zero by summability, also gives the exact cardinality of H. -/
theorem green_center :
    ((evenSites n).card : ℝ) = (sites n:ℝ) / 2 ∧ ∑ z ∈ evenSites n, greenAt z = 0 := by
  have h := hasSum_sum (s := evenSites n)
    (f := fun z t => single (2*t) 0 z - 1 / ((sites n:ℝ) / 2))
    (a := greenAt)
    (fun z hz => green_on_H z (mem_filter.mp hz).2)
  simp only [sum_sub_distrib, even_mass _ _ (show parity (0 : Point n) = 0 from rfl),
    sum_const, nsmul_eq_mul, mul_one_div] at h
  have hz := (summable_const_iff _).mp h.summable
  have hp := sites_pos (show 0 < n by have := NeZero.pos (2*n); omega)
  refine ⟨(div_eq_one_iff_eq (by positivity)).mp (sub_eq_zero.mp hz).symm, ?_⟩
  rw [hz] at h
  exact h.unique hasSum_zero

/-- The operator R on H is the actual two-step kernel of the torus walk. -/
theorem green_poisson (x : Point n) (hx : parity x = 0) :
    greenAt x - ∑ z ∈ evenSites n, single 2 x z * greenAt z =
      (if x = 0 then 1 else 0) - 1 / ((sites n:ℝ) / 2) := by
  have shift (t : ℕ) :
      ∑ z ∈ evenSites n, single 2 x z * single (2*t) 0 z = single (2*(t+1)) 0 x := by
    rw [Nat.mul_add, Nat.mul_one, single_convolution]
    have hsub : ∑ z ∈ evenSites n, single 2 x z * single (2*t) 0 z =
        ∑ z, single 2 x z * single (2*t) 0 z := by
      apply sum_subset (subset_univ _)
      intro z _ hz
      have he : single 2 x z = 0 := by
        apply forbidden_parity
        simp only [evenSites, mem_filter, mem_univ, true_and] at hz
        omega
      rw [he, zero_mul]
    rw [hsub]
    exact sum_congr rfl fun z _ => by rw [single_symm 2 x z, mul_comm]
  have h := hasSum_sum (s := evenSites n)
    (f := fun z t => single 2 x z * (single (2*t) 0 z - 1 / ((sites n:ℝ) / 2)))
    (a := fun z => single 2 x z * greenAt z)
    (fun z hz => (green_on_H z (mem_filter.mp hz).2).mul_left (single 2 x z))
  have hm : ∑ z ∈ evenSites n, single 2 x z = 1 := even_mass 1 x hx
  simp only [mul_sub, sum_sub_distrib, shift, ← sum_mul, hm, one_mul] at h
  have ht := (hasSum_nat_add_iff
    (f := fun t => single (2*t) 0 x - 1 / ((sites n:ℝ) / 2)) 1).mp h
  rw [sum_range_one, Nat.mul_zero, single_symm 0 (0 : Point n) x, single] at ht
  exact sub_eq_iff_eq_add'.mpr ((green_on_H x hx).unique ht)

end

/-! ## Summing the four signed contacts -/

section
variable {n : ℕ}

/-- Number of signed graphs through the state, retaining coincident images. -/
def contacts (x : State n) : ℝ := source graph (fun _ => 1) x

theorem contacts_live (x : State n) (hx : ¬ touch x) : contacts x = 0 := by
  apply live_source
  rintro i a rfl
  exact hx ((cover _).mpr ⟨i, rfl⟩)

/-- The reference mass of all four graphs, with multiplicity. -/
theorem contacts_uniform (hn : 0 < n) :
    avg (uniform (n := n)) contacts = 4 / ((sites n : ℝ) / 2) := by
  have hc : Fintype.card (Point n) = sites n := by
    simp only [Point, Fintype.card_prod, Fintype.card_fin, sites, sq]
  unfold avg contacts
  rw [source_sum]
  simp only [mul_one, graph_mass hn, sum_const, card_univ, hc, nsmul_eq_mul, Sign,
    Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = 8 * unitMass n * ((sites n:ℝ) * unitMass n) := by ring
    _ = _ := by rw [scaling hn, unitMass]; ring

variable [NeZero (2*n)]

/-- Probability of belonging to a specified signed graph at time t
in the unrestricted walk. -/
theorem graph_probability (t : ℕ) (x : State n) (s : Sign) :
    ∑ a, kernel transition t x (graph s a) =
      single (2*t) x.val.2 (reflect s x.val.1) := by
  rw [← restart]
  have perm : Function.Bijective (translate x.val.1) :=
    ⟨fun _ _ h => translate_cancel h, translate_onto _⟩
  symm
  refine Fintype.sum_bijective _ perm _ _ (fun z => ?_)
  rw [kernel_product]
  change _ = single t x.val.1 (translate x.val.1 z) * _
  rw [single_sub t x.val.1, translate_add_fin, add_sub_cancel_right]
  rfl

/-- The four-image Green potential of the actual pair. -/
def Wpair (x : State n) : ℝ := W (green n) x.val.1 x.val.2

theorem Wpair_series (x : State n) :
    HasSum (fun t => iter transition contacts t x - 4 / ((sites n:ℝ) / 2)) (Wpair x) := by
  have h := hasSum_sum (s := (univ : Finset Sign))
    (f := fun s t => single (2*t) x.val.2 (reflect s x.val.1) - 1 / ((sites n:ℝ) / 2))
    (fun s _ => green_series x.val.1 x.val.2 (parity_eq x) s)
  have hc : ∑ _s : Sign, (1:ℝ) / ((sites n:ℝ) / 2) = 4 / ((sites n:ℝ) / 2) := by
    simp only [sum_const, card_univ, Sign, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp only [sum_sub_distrib, hc, sum_signedValue] at h
  have he (t : ℕ) : iter transition contacts t x =
      ∑ s, single (2*t) x.val.2 (reflect s x.val.1) := by
    unfold contacts
    rw [kernel_apply, source_sum]
    simp only [mul_one, graph_probability]
  simp only [he, Wpair]
  exact h

/-- The Poisson equation, including the exact source on the meeting set. -/
theorem Wpair_poisson (x : State n) :
    Wpair x - act transition Wpair x = contacts x - 4 / ((sites n:ℝ) / 2) := by
  have tail : HasSum (fun t => iter transition contacts (t+1) x - 4 / ((sites n:ℝ) / 2))
      (act transition Wpair x) := by
    have h := hasSum_sum (s := univ)
      (f := fun y t => transition x y * (iter transition contacts t y - 4 / ((sites n:ℝ) / 2)))
      (fun y _ => (Wpair_series y).mul_left (transition x y))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, transition_row, one_mul] at h
    exact h
  have h := (hasSum_nat_add_iff
    (f := fun t => iter transition contacts t x - 4 / ((sites n:ℝ) / 2)) 1).mp tail
  rw [sum_range_one, iter] at h
  exact sub_eq_iff_eq_add'.mpr ((Wpair_series x).unique h)

theorem Wpair_drift (x : State n) (hx : ¬ touch x) :
    act transition Wpair x - Wpair x = 4 / ((sites n:ℝ) / 2) := by
  rw [← neg_sub, Wpair_poisson, contacts_live x hx, zero_sub, neg_neg]

theorem Wpair_uniform (hn : 0 < n) :
    avg (uniform (n := n)) Wpair = 0 := by
  have h := hasSum_sum (s := univ)
    (f := fun (x : State n) t =>
      uniform x * (iter transition contacts t x - 4 / ((sites n:ℝ) / 2)))
    (fun x _ => (Wpair_series x).mul_left (uniform x))
  have hc := contacts_uniform hn
  unfold avg at hc
  simp only [mul_sub, sum_sub_distrib, uniform_invariant.iter_mean, hc,
    ← sum_mul, uniform_unit hn, one_mul, sub_self] at h
  exact h.unique hasSum_zero

theorem Wpair_corners (hn : 0 < n) : Wpair (corner hn) = 4 * green n n n := by
  exact (W_at_corners hn (green n)).trans (by ring)

end

/-! ## Arrival times, survival probabilities and the mean -/

section
variable {n : ℕ} {p : State n → ℝ} (o : Occupation transition p touch)

/-- Expected visits to live states, counting the initial state if live. -/
def mean : ℝ := ∑ x, o.v x

/-- Mass surviving strictly past time t. -/
def survival (t : ℕ) : ℝ := ∑ x, if touch x then 0 else o.a t x

/-- Mass of first contacts at time t, including time zero. -/
def firstTime (t : ℕ) : ℝ := ∑ x, if touch x then o.a t x else 0

theorem firstTime_nonneg (t : ℕ) : 0 ≤ firstTime o t := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact o.arrival_nonneg t x
  · exact le_rfl

theorem firstTime_total : HasSum (firstTime o) 1 := by
  have hw (x : State n) : HasSum (fun t => if touch x then o.a t x else 0) (o.w x) := by
    by_cases hx : touch x
    · simp only [Occupation.w, if_pos hx]
      exact (o.finite x).hasSum
    · simp only [Occupation.w, if_neg hx]
      exact hasSum_zero
  rw [← o.mass]
  exact hasSum_sum (f := fun x t => if touch x then o.a t x else 0) (fun x _ => hw x)

theorem mean_tail : HasSum (survival o) (mean o) :=
  hasSum_sum (f := fun x t => if touch x then 0 else o.a t x) (fun x _ => o.hasSum_v x)

theorem survival_eq (t : ℕ) :
    survival o t = 1 - ∑ k ∈ range (t+1), firstTime o k := by
  have split (k : ℕ) : survival o k + firstTime o k = ∑ x, o.a k x := by
    rw [survival, firstTime, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split <;> simp
  induction t with
  | zero =>
    rw [sum_range_one, eq_sub_iff_add_eq, split, o.zero, o.unit]
  | succ t ih =>
    have step : ∑ y, o.a (t+1) y = survival o t := by
      simp only [o.step]
      rw [sum_comm]
      simp only [← mul_sum, o.row, mul_one, survival]
    rw [sum_range_succ, ← sub_sub, ← ih, eq_sub_iff_add_eq, split, step]

/-- The tail is computed from the actual first-contact time distribution. -/
theorem survival_tail (t : ℕ) :
    HasSum (fun k => if t < k then firstTime o k else 0) (survival o t) := by
  have h : HasSum (fun k => if t < k then 0 else firstTime o k)
      (∑ k ∈ range (t+1), firstTime o k) := by
    have hz (k : ℕ) (hk : k ∉ range (t+1)) :
        (if t < k then 0 else firstTime o k) = 0 := by
      rw [mem_range] at hk
      exact if_pos (by omega)
    have he : ∑ k ∈ range (t+1), (if t < k then 0 else firstTime o k) =
        ∑ k ∈ range (t+1), firstTime o k := by
      exact sum_congr rfl fun k hk => if_neg (by rw [mem_range] at hk; omega)
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero hz
  rw [survival_eq]
  exact ((firstTime_total o).sub h).congr_fun fun k => by split <;> simp

/-- Equality with the first moment, by interchanging two nonnegative sums. -/
theorem mean_first_moment :
    HasSum (fun k : ℕ => (k:ℝ) * firstTime o k) (mean o) := by
  let f (t k : ℕ) := if t < k then firstTime o k else 0
  have hr (t : ℕ) : ∑' k, f t k = survival o t := (survival_tail o t).tsum_eq
  have hc (k : ℕ) : ∑' t, f t k = (k:ℝ) * firstTime o k := by
    rw [tsum_eq_sum (s := range k) (fun t ht => if_neg (by rwa [mem_range] at ht))]
    rw [sum_congr rfl (fun t ht => show f t k = firstTime o k from if_pos (mem_range.mp ht)),
      sum_const, card_range, nsmul_eq_mul]
  have hp : 0 ≤ Function.uncurry f := by
    intro a
    change 0 ≤ if a.1 < a.2 then firstTime o a.2 else 0
    split
    · exact firstTime_nonneg o _
    · exact le_rfl
  have h := (summable_prod_of_nonneg hp).mpr
    ⟨fun t => (survival_tail o t).summable, by
      change Summable (fun t => ∑' k, f t k)
      simp only [hr]
      exact (mean_tail o).summable⟩
  have ht := h.prod_symm.prod.hasSum
  change HasSum (fun k => ∑' t, f t k) (∑' k, ∑' t, f t k) at ht
  rw [tsum_comm h] at ht
  simp only [hc, hr, (mean_tail o).tsum_eq] at ht
  exact ht

end

/-! ## Stopping at the first meeting -/

section
variable {n : ℕ} {p : State n → ℝ} (o : Occupation transition p touch)

/-- Flow balance applied to an arbitrary observable. -/
theorem stopped_balance (U : State n → ℝ) :
    avg o.w U - avg p U = avg o.v (fun x => act transition U x - U x) := by
  have h : (∑ y, (o.w y + o.v y) * U y) =
      ∑ y, (p y + ∑ x, o.v x * transition x y) * U y :=
    sum_congr rfl (fun y _ => by rw [o.flow y])
  simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc] at h
  have swap : (∑ y, ∑ x, o.v x * (transition x y * U y)) =
      avg o.v (act transition U) := by
    rw [sum_comm]
    simp only [avg, act, mul_sum]
  rw [swap] at h
  change avg o.w U + avg o.v U = avg p U + avg o.v (act transition U) at h
  rw [avg_sub]
  linarith only [h]

variable [NeZero (2*n)]

theorem stopped_Wpair :
    avg o.w Wpair = green n 0 0 + firstAverage o.w := by
  calc
    _ = avg o.w (fun x => green n 0 0 + trace (green n) (firstSite x)) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : o.w x = 0
      · simp [hx]
      have meet : project x.val.1 = project x.val.2 := of_decide_eq_true (o.support x hx)
      exact congrArg (o.w x * ·) (W_at_meeting add_comm add_assoc (green n) _ _ meet)
    _ = _ := by
      simp only [avg, mul_add, sum_add_distrib, ← sum_mul, o.mass, one_mul, firstAverage]

/-- Section 3 stopping identity for a law on the pair space.
Here (sites n)/2 is N, the size of the even subgroup. -/
theorem stop_identity :
    mean o = (sites n:ℝ) / 2 / 4 *
      (green n 0 0 + firstAverage o.w - avg p Wpair) := by
  have drift : avg o.v (fun x => act transition Wpair x - Wpair x) =
      mean o * (4 / ((sites n:ℝ) / 2)) := by
    rw [mean, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : o.v x = 0
    · simp [hx]
    · exact congrArg (o.v x * ·) (Wpair_drift x (o.live x hx))
  rw [← stopped_Wpair o, stopped_balance o, drift]
  have hp := sites_pos (show 0 < n by have := NeZero.pos (2*n); omega)
  field_simp
  ring

/-- Point-source version, valid at live and already-met starts. -/
theorem stop_point (hn : 0 < n) (x : State n) :
    let law := occupation hn (fun y => if y = x then 1 else 0)
      (by intro y; dsimp only; split <;> norm_num) (by simp)
    mean law = (sites n:ℝ) / 2 / 4 *
      (green n 0 0 + firstAverage law.w - Wpair x) := by
  dsimp only
  rw [stop_identity]
  simp only [avg, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

theorem mean_stationary (hn : 0 < n) :
    mean (stationaryLaw hn) = (n:ℝ)^2 / 2 *
      (green n 0 0 + firstAverage (stationaryLaw hn).w) := by
  rw [stop_identity, Wpair_uniform hn, sub_zero, sites]
  push_cast
  ring

theorem mean_corners (hn : 0 < n) :
    mean (cornersLaw hn) = (n:ℝ)^2 / 2 *
      (green n 0 0 + firstAverage (cornersLaw hn).w - 4 * green n n n) := by
  rw [stop_identity]
  simp only [avg, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
    Wpair_corners, sites]
  push_cast
  ring

/-- Difference between the two actual means, normalized by n².
Only the value at zero is assigned by convention. -/
def gap (n : ℕ) : ℝ :=
  if hn : 0 < n then (mean (cornersLaw hn) - mean (stationaryLaw hn)) / (n:ℝ)^2 else 0

theorem gap_exact (hn : 0 < n) :
    gap n + 2 * green n n n =
      (firstAverage (cornersLaw hn).w - firstAverage (stationaryLaw hn).w) / 2 := by
  rw [gap, dif_pos hn, mean_corners, mean_stationary]
  field_simp
  ring

/-- Finite-size estimate with the same explicit constant as the trace bound. -/
theorem gap_bound (hn : 1 < n) :
    |gap n + 2 * green n n n| ≤ boundC / Real.log n := by
  rw [gap_exact (show 0 < n by omega), abs_le]
  obtain ⟨h₁,h₂⟩ := first_meeting hn
  rw [abs_le] at h₁ h₂
  constructor <;> linarith only [h₁, h₂]

end

#print axioms even_mass
#print axioms green_center
#print axioms green_poisson
#print axioms contacts_live
#print axioms contacts_uniform
#print axioms graph_probability
#print axioms Wpair_series
#print axioms Wpair_poisson
#print axioms Wpair_drift
#print axioms Wpair_uniform
#print axioms Wpair_corners
#print axioms firstTime_nonneg
#print axioms firstTime_total
#print axioms mean_tail
#print axioms survival_eq
#print axioms survival_tail
#print axioms mean_first_moment
#print axioms stopped_balance
#print axioms stopped_Wpair
#print axioms stop_identity
#print axioms stop_point
#print axioms mean_stationary
#print axioms mean_corners
#print axioms gap_exact
#print axioms gap_bound

end Meeting.Three
