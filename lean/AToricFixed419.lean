import AToricPeriodicBundle419
import Mathlib.Tactic.LinearCombination
import AToricAdjacentChain419

namespace AToricFixed419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricScalar419 AToricAdjacentChain419
universe u
variable {R : Type u} [CommRing R] [IsDomain R] (g x y a b : R)
local notation "D" => Q g
noncomputable def fixedMk : R →+* D := Ideal.Quotient.mk _
local notation "π" => fixedMk g

omit [IsDomain R] in
theorem fact (e : g = rel x y a b) : π x*π y = π a*π b := by
  have h0 : π (rel x y a b) = 0 := by
    rw [← e]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  apply sub_eq_zero.mp
  simpa [rel] using h0

abbrev FI := Ideal.span ({π x,π a} : Set D)

noncomputable def fixedAug : F D ⟶ ModuleCat.of D (FI g x a) :=
  ModuleCat.ofHom {
    toFun p := ⟨π x*p.1+π a*p.2,
      Ideal.mem_span_pair.mpr ⟨p.1,p.2,by ring⟩⟩
    map_add' := by intros p q; apply Subtype.ext; simp; ring
    map_smul' := by intros c p; apply Subtype.ext; simp [smul_eq_mul]; ring }

omit [IsDomain R] in
theorem fixedAug_diff (e : g = rel x y a b) :
    dif (π x) (π y) (π a) (π b) 0 ≫ fixedAug g x a = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change π x*(-π a*p.1 + -π y*p.2) + π a*(π x*p.1+π b*p.2) = 0
  linear_combination -p.2*fact g x y a b e

noncomputable def fixedPi (e : g = rel x y a b) :
    chain (π x) (π y) (π a) (π b) (fact g x y a b e) ⟶
      (ChainComplex.single₀ (ModuleCat D)).obj (ModuleCat.of D (FI g x a)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨fixedAug g x a,by
      have hh := ChainComplex.of_d (fun _ => F D) (dif (π x) (π y) (π a) (π b))
        (dif_square _ _ _ _ (fact g x y a b e)) (0 : ℕ)
      rw [show (chain (π x) (π y) (π a) (π b) (fact g x y a b e)).d 1 0 =
        dif (π x) (π y) (π a) (π b) 0 from hh]
      exact fixedAug_diff g x y a b e⟩

omit [IsDomain R] in
@[simp] theorem fixedPi_zero (e : g = rel x y a b) :
    (fixedPi g x y a b e).f 0 = fixedAug g x a :=
  by simp [fixedPi]

omit [IsDomain R] in
theorem same_diff (n : ℕ) :
    dif (π x) (π y) (π a) (π b) n = if n%2=0 then
      matrix (-π a) (-π y) (π x) (π b) else matrix (π b) (π y) (-π x) (-π a) := rfl

noncomputable def fixedIso (hf : rel x y a b ≠ 0) :
    chain (Ideal.Quotient.mk (Ideal.span {rel x y a b}) x)
      (Ideal.Quotient.mk (Ideal.span {rel x y a b}) y)
      (Ideal.Quotient.mk (Ideal.span {rel x y a b}) a)
      (Ideal.Quotient.mk (Ideal.span {rel x y a b}) b)
      (fact (rel x y a b) x y a b rfl) ≅ complex x y a b hf :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    change j+1 = i at hij
    subst i
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    symm
    let m := fixedMk (rel x y a b)
    have e1 := ChainComplex.of_d (fun _ => F (Q (rel x y a b)))
      (dif (m x) (m y) (m a) (m b))
      (dif_square _ _ _ _ (fact (rel x y a b) x y a b rfl)) j
    have e2 := ChainComplex.of_d (fun _ => F (Q (rel x y a b)))
      (diff x y a b) (diff_square x y a b hf) j
    change (chain (m x) (m y) (m a) (m b) (fact (rel x y a b) x y a b rfl)).d (j+1) j =
      (complex x y a b hf).d (j+1) j
    refine e1.trans (?_ : dif (m x) (m y) (m a) (m b) j = _)
    refine Eq.trans ?_ e2.symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    by_cases h : j%2=0 <;> apply Prod.ext <;>
      simp [dif,diff,h,ld,ud,lower,upper,matrix,sub_eq_add_neg,m,fixedMk])

theorem fixedQuasi (e : g = rel x y a b) (hg : g ≠ 0)
    (hx : Prime x) (ha : ¬ x ∣ a) : QuasiIso (fixedPi g x y a b e) := by
  subst g
  have hh : fixedPi (rel x y a b) x y a b rfl =
      (fixedIso x y a b hg).hom ≫ augmentation x y a b hg hx ha := by
    apply (ChainComplex.toSingle₀Equiv _ _).injective
    apply Subtype.ext
    change (fixedPi (rel x y a b) x y a b rfl).f 0 =
      (fixedIso x y a b hg).hom.f 0 ≫ (augmentation x y a b hg hx ha).f 0
    rw [fixedPi_zero]
    simp [fixedIso,augmentation]
    rfl
  rw [hh]
  letI := aug_quasi x y a b hg hx ha
  infer_instance

noncomputable def fixedResolution (e : g = rel x y a b) (hg : g ≠ 0)
    (hx : Prime x) (ha : ¬ x ∣ a) :
    ProjectiveResolution (ModuleCat.of D (FI g x a)) where
  complex := chain (π x) (π y) (π a) (π b) (fact g x y a b e)
  projective := fun _ =>
    ModuleCat.projective_of_free
      ((Basis.singleton (PUnit : Type) D).prod (Basis.singleton (PUnit : Type) D))
  «π» := fixedPi g x y a b e
  quasiIso := fixedQuasi g x y a b e hg hx ha

#print axioms fact
#print axioms fixedPi_zero
#print axioms fixedIso
#print axioms fixedQuasi
#print axioms fixedResolution
end AToricFixed419
