import PFTerm
namespace SmithJet.Pf
open Finset PowerSeries
noncomputable section
variable {k : Type} [Field k] {N n r p : ℕ} {a : ℕ → ℕ} {D : ℕ → ℕ → k⟦X⟧}

def Lifts (k : Type) [Field k] (N n r : ℕ) (a : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ D : ℕ → ℕ → k⟦X⟧, Close N n a D ∧
  ∀ I : Finset ℕ, I.card=2*(r+1) → I ⊆ range n → X^p ∣ pf D (r+1) I

def Arc (k : Type) [Field k] (N n r : ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ D : ℕ → ℕ → k⟦X⟧, Close N n a D ∧
  ∀ I : Finset ℕ, I.card=2*(r+1) → I ⊆ range n → pf D (r+1) I=0

theorem Arc.finite (h : Arc k N n r a) (p : ℕ) : Lifts k N n r a p := by
  obtain ⟨D,h,e⟩ := h
  exact ⟨D,h,fun I c s => by rw [e I c s]; exact dvd_zero _⟩

theorem first (d : Close N n a D) (size : 2*(r+1)≤n) (h : Valid N r a) (e : a r<N) :
    X^p ∣ pf D (r+1) (twice (range (r+1))) ↔ p≤pref a (r+1) := by
  have v : ∀ i<r+1, a i<N := fun i hi => lt_of_le_of_lt (h.asc (Nat.le_of_lt_succ hi)) e
  let M := mates (range (r+1))
  let L := matchings (r+1) (twice (range (r+1)))
  have bad : X^(pref a (r+1)+1) ∣ ∑ E ∈ L.erase M,weight D E := by
    apply dvd_sum
    intro E he
    exact vanishing d size v (mem_erase.mp he).2 (mem_erase.mp he).1
  obtain ⟨w,hw⟩ := bad
  obtain ⟨u,hu,good⟩ := product_good d size v (Subset.refl _)
  have hm : M ∈ L := mates_match (card_range _)
  have first : weight D M=X^pref a (r+1)*u := by
    rw [weight,show cross M=0 from mates_cross _,pow_zero,one_mul];exact good
  change X^p ∣ ∑ E ∈ L,weight D E ↔ _
  rw [←add_sum_erase L (weight D) hm,first,hw,pow_succ,mul_assoc,←mul_add]
  exact sharp (by simp [hu])

theorem can (k : Type) [Field k] (n : ℕ) (h : Valid N r a) (ar : a r=N) :
    Arc k N n r a := by
  let D : ℕ → ℕ → k⟦X⟧ := fun i j => if i/2<r then form X a i j else 0
  refine ⟨D,?_,?_⟩
  · intro i j ij _
    by_cases pi : packed (i,j)
    · have h1 : form (X:k⟦X⟧) a i j=X^a (i/2) := if_pos pi
      simp only [D,h1]
      split
      · simp
      have eq : a (i/2)=N := le_antisymm (h.cap _) (ar ▸ h.asc (by omega : r ≤ i/2))
      rw [eq];simp
    simp [D,off_pair (X:k⟦X⟧) a (i,j) ij pi]
  intro I _ _
  apply sum_eq_zero
  intro E hE
  by_contra nz
  have all (e : Ed) (he : e∈E) : packed e ∧ e.1/2<r := by
    have ne : D e.1 e.2≠0 := fun en => nz (mul_eq_zero_of_right _ (prod_eq_zero he en))
    constructor
    · by_contra np
      exact ne (by simp [D,off_pair (X:k⟦X⟧) a e ((matching.mp hE).2.2.2 e he) np])
    exact lt_of_not_ge (fun ng => ne (if_neg (not_lt.mpr ng)))
  have sub : indicesOf E ⊆ range r := by
    intro l hl
    obtain ⟨e,he,rfl⟩ := mem_image.mp hl
    exact mem_range.mpr (all _ he).2
  have lim := card_le_card sub
  rw [(forced hE (fun e he => (all e he).1)).1,card_range] at lim
  omega

theorem twice_sub (size : 2*r≤n) : twice (range r) ⊆ range n := by
  intro i hi
  have := mem_range.mp (mem_twice.mp hi)
  exact mem_range.mpr (by omega)

theorem finite_test (k : Type) [Field k] (size : 2*(r+1)≤n) (h : Valid N r a) (p : ℕ) :
    Lifts k N n r a p ↔ len N r a r=content N r a ∨ p≤bound N r a := by
  rw [h.detect,h.recover]
  constructor
  · rintro ⟨D,u,d⟩
    by_cases e : a r=N
    · exact Or.inl e
    exact Or.inr ((first u size h (lt_of_le_of_ne (h.cap _) e)).mp
      (d _ (by rw [card_twice,card_range];omega) (twice_sub size)))
  rintro (e | e)
  · exact (can k n h e).finite p
  refine ⟨form X a,fun i j _ _ => by simp,?_⟩
  intro I _ _
  by_cases ne : pf (form (X:k⟦X⟧) a) (r+1) I=0
  · rw [ne]; exact dvd_zero _
  obtain ⟨s,card,rfl⟩ := pf_support ne
  rw [pf_mates card]
  exact pow_dvd_pow _ (e.trans (pref_min h.asc s card))

theorem arc_test (k : Type) [Field k] (size : 2*(r+1)≤n) (h : Valid N r a) :
    Arc k N n r a ↔ len N r a r=content N r a := by
  constructor
  · intro v
    exact ((finite_test k size h _).mp (v.finite (bound N r a+1))).resolve_right (by omega)
  exact fun e => can k n h (h.detect.mp e)
end
end SmithJet.Pf
