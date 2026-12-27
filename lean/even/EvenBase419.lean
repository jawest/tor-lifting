import AToricTransport419
import AToricHomologyTest419
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

namespace EvenBase419
open CategoryTheory CategoryTheory.Limits MonoidalCategory
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
noncomputable abbrev res := ModuleCat.restrictScalars.{u} f
noncomputable abbrev extS := ModuleCat.extendScalars.{u,u,u} f
noncomputable abbrev coeffObj := (res f).obj (ModuleCat.of S S)
noncomputable abbrev tensorS := (tensoringLeft (ModuleCat.{u} R)).obj (coeffObj f)
noncomputable abbrev view (A : Type u) [CommRing A] :=
  HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} A) (ComplexShape.down ℕ) 2 1 0
noncomputable def toShort (A : Type u) [CommRing A] :
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.down ℕ) 1) ≅
      view A ⋙ ShortComplex.homologyFunctor (ModuleCat.{u} A) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq'; rfl) (by simp)

variable {X : ModuleCat.{u} R} (P : ProjectiveResolution X)
noncomputable abbrev baseShort :=
  (view S).obj (((extS f).mapHomologicalComplex _).obj P.complex)
noncomputable abbrev tensorShort :=
  (view R).obj (((tensorS f).mapHomologicalComplex _).obj P.complex)
noncomputable abbrev actual (M : ModuleCat.{u} R) :=
  ((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj (coeffObj f)).obj M
noncomputable abbrev extended (M : ModuleCat.{u} R) := ((extS f).leftDerived 1).obj M

noncomputable def endpointIso : extended f X ≅ (baseShort f P).homology :=
  P.isoLeftDerivedObj (extS f) 1 ≪≫
    (toShort S).app (((extS f).mapHomologicalComplex _).obj P.complex)
noncomputable def tensorIso : actual f X ≅ (tensorShort f P).homology :=
  P.isoLeftDerivedObj (tensorS f) 1 ≪≫
    (toShort R).app (((tensorS f).mapHomologicalComplex _).obj P.complex)

noncomputable def shortIso :
    tensorShort f P ≅ (baseShort f P).map (res f) := Iso.refl _

noncomputable def baseChange :
    actual f X ≅ (res f).obj (extended f X) :=
  tensorIso f P ≪≫ (ShortComplex.homologyFunctor _).mapIso (shortIso f P) ≪≫
    (baseShort f P).mapHomologyIso (res f) ≪≫ (res f).mapIso (endpointIso f P).symm

noncomputable def multiply (s : S) (Y : ModuleCat.{u} S) : Y ⟶ Y :=
  ModuleCat.ofHom (s • LinearMap.id : Y →ₗ[S] Y)

noncomputable def scalarNat (s : S) : res f ⟶ res f where
  app Y := (res f).map (multiply s Y)
  naturality Y Z g := by
    rw [← Functor.map_comp,← Functor.map_comp]
    congr 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (map_smul g.hom s x).symm

noncomputable abbrev coeffMap (s : S) : coeffObj f ⟶ coeffObj f :=
  (scalarNat f s).app (ModuleCat.of S S)
noncomputable abbrev tensorNat (s : S) : tensorS f ⟶ tensorS f :=
  (tensoringLeft (ModuleCat.{u} R)).map (coeffMap f s)
noncomputable abbrev torAction (s : S) (M : ModuleCat.{u} R) : actual f M ⟶ actual f M :=
  ((CategoryTheory.Tor (ModuleCat.{u} R) 1).map (coeffMap f s)).app M

theorem tensor_action (s : S) (M : ModuleCat.{u} R) :
    (tensorNat f s).app M = (scalarNat f s).app ((extS f).obj M) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b m
  rfl

#print axioms baseChange
#print axioms tensor_action
end EvenBase419

