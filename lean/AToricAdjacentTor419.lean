import AToricFixed419

namespace AToricAdjacentTor419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricScalar419 AToricAdjacentChain419 AToricFixed419 AToricTransport419
universe u
variable {R : Type u} [CommRing R] [IsDomain R] (x y a b z : R)
local notation "g" => rel x y a (z*b)
local notation "D" => Q g
local notation "π" => fixedMk g

omit [IsDomain R] in
theorem rel_eq : g = rel x y (z*a) b := by unfold rel; ring

noncomputable def tgtRes (hg : g ≠ 0) (hx : Prime x) (ha : ¬ x ∣ a) :=
  fixedResolution g x y a (z*b) rfl hg hx ha
noncomputable def srcRes (hg : g ≠ 0) (hx : Prime x) (ha : ¬ x ∣ z*a) :=
  fixedResolution g x y (z*a) b (rel_eq x y a b z) hg hx ha

omit [IsDomain R] in
theorem i_le : FI g x (z*a) ≤ FI g x a := by
  rw [FI, Ideal.span_le]
  intro p hp
  have he : p = π x ∨ p = π (z*a) := by simpa using hp
  rcases he with rfl | rfl
  · exact Ideal.subset_span (by simp)
  · rw [map_mul]
    exact (FI g x a).mul_mem_left _ (Ideal.subset_span (by simp))

noncomputable def idealInc :
    ModuleCat.of D (FI g x (z*a)) ⟶ ModuleCat.of D (FI g x a) :=
  ModuleCat.ofHom (Submodule.inclusion (i_le x y a b z))

noncomputable def liftInc (hg : g ≠ 0) (hx : Prime x) (ha : ¬ x ∣ a)
    (haz : ¬ x ∣ z*a) : (srcRes x y a b z hg hx haz).complex ⟶
      (tgtRes x y a b z hg hx ha).complex :=
  ChainComplex.ofHom _ _ (dif_square _ _ _ _ (fact g x y (z*a) b (rel_eq x y a b z)))
    _ _ (dif_square _ _ _ _ (fact g x y a (z*b) rfl)) (dg (π z)) (by
    intro n
    change dg (π z) (n+1) ≫ dif (π x) (π y) (π a) (π (z*b)) n =
      dif (π x) (π y) (π (z*a)) (π b) n ≫ dg (π z) n
    simpa only [map_mul] using adjacent_inc_comm (π x) (π y) (π a) (π b) (π z) n)

theorem liftInc_aug (hg : g ≠ 0) (hx : Prime x) (ha : ¬ x ∣ a)
    (haz : ¬ x ∣ z*a) :
    (liftInc x y a b z hg hx ha haz).f 0 ≫ (tgtRes x y a b z hg hx ha).π.f 0 =
      (srcRes x y a b z hg hx haz).π.f 0 ≫ idealInc x y a b z := by
  change dg (π z) 0 ≫ (fixedPi g x y a (z*b) rfl).f 0 =
    (fixedPi g x y (z*a) b (rel_eq x y a b z)).f 0 ≫ idealInc x y a b z
  rw [fixedPi_zero,fixedPi_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change π x*(matrix 1 0 0 (π z) p).1 + π a*(matrix 1 0 0 (π z) p).2 =
    π x*p.1+π (z*a)*p.2
  simp [matrix]
  ring

variable {B : Type u} [CommRing B]

theorem actual_derived_comm (f : D →+* B) (hg : g ≠ 0) (hx : Prime x) (ha : ¬ x ∣ a)
    (haz : ¬ x ∣ z*a) (n : ℕ) :
    ((ModuleCat.extendScalars.{u,u,u} f).leftDerived n).map (idealInc x y a b z) ≫
      ((tgtRes x y a b z hg hx ha).isoLeftDerivedObj (ModuleCat.extendScalars f) n).hom =
    ((srcRes x y a b z hg hx haz).isoLeftDerivedObj (ModuleCat.extendScalars f) n).hom ≫
      ((ModuleCat.extendScalars f).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ n).map (liftInc x y a b z hg hx ha haz) :=
  ProjectiveResolution.isoLeftDerivedObj_hom_naturality _ _ _ _
    (liftInc_aug x y a b z hg hx ha haz) _ _

theorem actual_derived_entries (f : D →+* B) (hg : g ≠ 0) (hx : Prime x) (ha : ¬ x ∣ a)
    (haz : ¬ x ∣ z*a) (n : ℕ) :
    (ModuleCat.extendScalars f).map ((liftInc x y a b z hg hx ha haz).f n) ≫ (ciso f).hom =
      (ciso f).hom ≫ dg (f (π z)) n := by
  by_cases h : n%2=0
  · simpa [liftInc,dg,h] using extend_diag f 1 (π z)
  · simpa [liftInc,dg,h] using extend_diag f (π z) 1

#print axioms idealInc
#print axioms liftInc
#print axioms liftInc_aug
#print axioms actual_derived_comm
#print axioms actual_derived_entries
end AToricAdjacentTor419
