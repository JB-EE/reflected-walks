import OriginDef
noncomputable section
namespace Meeting.Three
open Finset Real Filter
variable {n m k : ℕ}

def regular (n : ℕ) : ℝ := ∑ p ∈ rect n ×ˢ rect n, errCell n p

theorem rect_card (n : ℕ) : #(rect n) = 2*n := by
  rw [rect,Int.card_Icc]; omega

private theorem scaled (_hm : 0 < m) {i : ℤ} {u : ℕ} (hi : i ∈ rect n) (hu : u < m) :
    (m:ℤ)*i + u ∈ rect (m*n) := by
  simp only [rect,mem_Icc,Nat.cast_mul] at hi ⊢
  have a := mul_le_mul_of_nonneg_left hi.1 (Int.natCast_nonneg m)
  have c := mul_le_mul_of_nonneg_left hi.2 (Int.natCast_nonneg m)
  rw [mul_neg] at a
  rw [mul_sub,mul_one] at c
  omega

theorem sub_mem (hm : 0 < m) {p : ℤ × ℤ} (hp : p ∈ rect n ×ˢ rect n)
    {u : ℕ × ℕ} (hu : u ∈ range m ×ˢ range m) :
    subCell m p u ∈ rect (m*n) ×ˢ rect (m*n) := by
  rw [mem_product] at hp
  simp only [mem_product,mem_range] at hu
  exact mem_product.mpr ⟨scaled hm hp.1 hu.1,scaled hm hp.2 hu.2⟩

private theorem recover {i j : ℤ} {u v : ℕ} (hu : u < m) (hv : v < m)
    (h : (m:ℤ)*i+u = (m:ℤ)*j+v) : i=j ∧ u=v := by
  have a : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hi|hi
    · have := mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) (Int.natCast_nonneg m)
      rw [mul_add,mul_one] at this
      omega
    · have := mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) (Int.natCast_nonneg m)
      rw [mul_add,mul_one] at this
      omega
  subst j
  exact ⟨rfl,by omega⟩

theorem refine_sum (hm : 0 < m) (n : ℕ) :
    regular (m*n) = ∑ p ∈ rect n ×ˢ rect n,
      ∑ u ∈ range m ×ˢ range m, errCell (m*n) (subCell m p u) := by
  let D := (rect n ×ˢ rect n) ×ˢ (range m ×ˢ range m)
  let R := rect (m*n) ×ˢ rect (m*n)
  let f := fun v : (ℤ × ℤ) × (ℕ × ℕ) => subCell m v.1 v.2
  have hmap : Set.MapsTo f ↑D ↑R := by
    intro x hx
    exact sub_mem hm (mem_product.mp hx).1 (mem_product.mp hx).2
  have hinj : Set.InjOn f ↑D := by
    rintro ⟨⟨x,y⟩,⟨u,v⟩⟩ hx ⟨⟨z,w⟩,⟨a,d⟩⟩ hz h
    simp only [D,mem_coe,mem_product,mem_range] at hx hz
    simp only [f,subCell,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := recover hx.2.1 hz.2.1 h.1
    obtain ⟨rfl,rfl⟩ := recover hx.2.2 hz.2.2 h.2
    rfl
  have hcard : #R ≤ #D := by
    simp only [D,R,card_product,rect_card,card_range]
    exact le_of_eq (by ring)
  have hsur := surjOn_of_injOn_of_card_le f hmap hinj hcard
  have hsum : (∑ v ∈ D, errCell (m*n) (f v)) = regular (m*n) := by
    unfold regular
    refine sum_bij (fun v _ => f v) (fun _ h => hmap h) (fun _ ha _ hc => hinj ha hc)
      ?_ (fun _ _ => rfl)
    intro p hp
    obtain ⟨v,hv,h⟩ := hsur hp
    exact ⟨v,hv,h⟩
  rw [← hsum]
  exact sum_product _ _ _

theorem near_cell (hm : 0 < m) (hn : 0 < n) {p : ℤ × ℤ}
    (hp : p ∈ rect n ×ˢ rect n) {u : ℕ × ℕ} (hu : u ∈ range m ×ˢ range m) :
    |errCell n p - (m:ℝ)^2 * errCell (m*n) (subCell m p u)| ≤ 8/(n:ℝ)^2 := by
  have h (d : ℕ) (hd : 0 < d) (z : ℤ × ℤ) (hz : z ∈ rect d ×ˢ rect d) :
      |errCell d z| ≤ 4/(d:ℝ)^2 := by
    simp only [rect,mem_product,mem_Icc] at hz
    refine (weight_error hd z.1 z.2 (by rw [abs_le];omega) (by rw [abs_le];omega)).trans ?_
    rw [side,mul_pow,← div_div]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_le_four,Real.pi_pos]) (sq_nonneg _)
  have hh := h (m*n) (by positivity) _ (sub_mem hm hp hu)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg (m:ℝ))]
  apply (add_le_add (h n hn p hp) (mul_le_mul_of_nonneg_left hh (sq_nonneg _))).trans
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp;ring)

#print axioms refine_sum
#print axioms near_cell
end Meeting.Three
