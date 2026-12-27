import DRNumbers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
namespace SmithJet.Pf
open Finset
noncomputable section

abbrev Ed := ℕ × ℕ
def pair (i : ℕ) : Ed := (2*i,2*i+1)
def packed (e : Ed) : Prop := e=pair (e.1 / 2)
instance decPacked (e : Ed) : Decidable (packed e) := inferInstanceAs (Decidable (e=pair (e.1/2)))
def ends (E : Finset Ed) := E.image Prod.fst ∪ E.image Prod.snd
def mates (s : Finset ℕ) := s.image pair
def twice (s : Finset ℕ) := ends (mates s)
def indicesOf (E : Finset Ed) := E.image (fun e => e.1/2)

/-- An oriented perfect matching, with smaller endpoint first in each pair. -/
def matchings (r : ℕ) (I : Finset ℕ) :=
  ((I ×ˢ I).powerset).filter (fun E =>
    E.card=r ∧ I.card=r+r ∧ ends E=I ∧ ∀ e∈E,e.1<e.2)

def cross (E : Finset Ed) :=
  ((E ×ˢ E).filter fun p =>
    p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2).card

variable {r i : ℕ} {I s : Finset ℕ} {E : Finset Ed}

theorem mem_twice : i ∈ twice s ↔ i/2 ∈ s := by
  simp only [twice,ends,mates,mem_union,mem_image,pair]
  constructor
  · rintro (⟨_,⟨j,hj,rfl⟩,rfl⟩|⟨_,⟨j,hj,rfl⟩,rfl⟩) <;>
      dsimp <;> convert hj using 1 <;> omega
  intro h
  by_cases h0 : 2*(i/2)=i
  · exact Or.inl ⟨_,⟨_,h,rfl⟩,h0⟩
  exact Or.inr ⟨_,⟨_,h,rfl⟩,by dsimp;omega⟩

theorem pair_inj : Function.Injective pair := by
  intro i j e; simp only [pair,Prod.mk.injEq] at e;omega

theorem card_mates (s : Finset ℕ) : (mates s).card=s.card :=
  card_image_of_injective _ pair_inj

theorem card_twice (s : Finset ℕ) : (twice s).card=s.card+s.card := by
  unfold twice ends mates
  rw [image_image,image_image,card_union_of_disjoint]
  · rw [card_image_of_injective,card_image_of_injective] <;>
      (intro i j e; simp only [Function.comp_apply,pair] at e;omega)
  rw [disjoint_left]
  simp only [mem_image,Function.comp_apply,pair]
  rintro _ ⟨i,_,rfl⟩ ⟨j,_,e⟩;omega

theorem matching : E ∈ matchings r I ↔
    E.card=r ∧ I.card=r+r ∧ ends E=I ∧ ∀ e∈E,e.1<e.2 := by
  rw [matchings,mem_filter,and_iff_right_iff_imp]
  rintro ⟨_,_,rfl,_⟩
  rw [mem_powerset]
  intro e he
  exact mem_product.mpr ⟨mem_union_left _ (mem_image_of_mem _ he),
    mem_union_right _ (mem_image_of_mem _ he)⟩

theorem mates_match (h : s.card=r) : mates s ∈ matchings r (twice s) := by
  refine matching.mpr ⟨(card_mates s).trans h,by rw [card_twice,h],rfl,?_⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact Nat.lt_succ_self _

theorem mates_cross (s : Finset ℕ) : cross (mates s)=0 := by
  rw [cross,card_eq_zero]
  ext e
  apply iff_of_false _ (by simp)
  intro he
  obtain ⟨m,h,j,_⟩ := mem_filter.mp he
  obtain ⟨i,_,e1⟩ := mem_image.mp (mem_product.mp m).1
  rw [←e1] at h j
  simp only [pair] at h j
  omega

theorem mates_id (p : ∀ e∈E, packed e) : mates (indicesOf E)=E := by
  ext e
  simp only [mates,indicesOf,mem_image]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rwa [←show u=pair (u.1/2) from p u hu]
  intro h
  exact ⟨_,⟨e,h,rfl⟩,(p e h).symm⟩

theorem twice_inj : Function.Injective twice := by
  intro s t e
  ext i
  have h : 2*i ∈ twice s ↔ 2*i ∈ twice t := by rw [e]
  rwa [mem_twice,mem_twice,show 2*i/2=i by omega] at h

theorem forced (h : E ∈ matchings r I) (p : ∀ e∈E,packed e) :
    (indicesOf E).card=r ∧ twice (indicesOf E)=I := by
  have e := mates_id p
  exact ⟨by rw [←card_mates,e];exact (matching.mp h).1,
    by rw [twice,e];exact (matching.mp h).2.2.1⟩

variable {B : Type} [CommRing B] {a : ℕ → ℕ} {t : B}
def weight (D : ℕ → ℕ → B) (E : Finset Ed) :=
  (-1:B)^cross E * ∏ e ∈ E,D e.1 e.2
def pf (D : ℕ → ℕ → B) (r : ℕ) (I : Finset ℕ) :=
  ∑ E ∈ matchings r I,weight D E

def form (t : B) (a : ℕ → ℕ) (i j : ℕ) : B :=
  if packed (i,j) then t^a (i/2) else if packed (j,i) then -(t^a (j/2)) else 0

theorem on_pair (t : B) (a : ℕ → ℕ) (i : ℕ) : form t a (2*i) (2*i+1)=t^a i := by
  rw [form,if_pos,show 2*i/2=i by omega]
  unfold packed;dsimp;rw [show 2*i/2=i by omega];rfl

theorem off_pair (t : B) (a : ℕ → ℕ) (e : Ed) (h : e.1<e.2) (p : ¬packed e) :
    form t a e.1 e.2=0 := by
  rw [form,if_neg p,if_neg]
  simp only [packed,pair,Prod.mk.injEq,not_and]
  omega

theorem weight_mates (s : Finset ℕ) :
    weight (form t a) (mates s)=t^(∑ i ∈ s,a i) := by
  rw [weight,mates_cross,pow_zero,one_mul,mates,prod_image pair_inj.injOn]
  simp only [pair,on_pair,prod_pow_eq_pow_sum]

theorem nz_form (h : E ∈ matchings r I) (nz : weight (form t a) E≠0) :
    ∀ e∈E, packed e := by
  intro e he
  by_contra ne
  exact nz (mul_eq_zero_of_right _ (prod_eq_zero he (off_pair t a e ((matching.mp h).2.2.2 e he) ne)))

theorem pf_mates (h : s.card=r) : pf (form t a) r (twice s)=t^(∑ i ∈ s,a i) := by
  rw [pf,sum_eq_single_of_mem _ (mates_match h),weight_mates]
  intro E he ne
  by_contra nz
  have p := nz_form he nz
  have eq := twice_inj (forced he p).2
  exact ne ((mates_id p).symm.trans (congrArg mates eq))

theorem pf_support (nz : pf (form t a) r I≠0) :
    ∃ s : Finset ℕ, s.card=r ∧ twice s=I := by
  obtain ⟨E,he,h⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact ⟨_,forced he (nz_form he h)⟩
end
end SmithJet.Pf
