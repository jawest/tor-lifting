import EvenBase419
namespace EvenBase419
open CategoryTheory CategoryTheory.Limits MonoidalCategory
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
variable {X : ModuleCat.{u} R} (P : ProjectiveResolution X)

noncomputable abbrev chainAction (s : S) :=
  (NatTrans.mapHomologicalComplex (tensorNat f s) (ComplexShape.down ℕ)).app P.complex

theorem on_short (s : S) :
    (view R).map (chainAction f P s) = (baseShort f P).mapNatTrans (scalarNat f s) := by
  apply ShortComplex.hom_ext
  · exact tensor_action f s (P.complex.X 2)
  · exact tensor_action f s (P.complex.X 1)
  · exact tensor_action f s (P.complex.X 0)

theorem on_tensor (s : S) :
    torAction f s X ≫ (tensorIso f P).hom =
      (tensorIso f P).hom ≫ ShortComplex.homologyMap ((view R).map (chainAction f P s)) := by
  have eq : torAction f s X = (P.isoLeftDerivedObj (tensorS f) 1).hom ≫
      (HomologicalComplex.homologyFunctor _ _ 1).map (chainAction f P s) ≫
        (P.isoLeftDerivedObj (tensorS f) 1).inv :=
    ProjectiveResolution.leftDerived_app_eq (tensorNat f s) P 1
  rw [eq,tensorIso]
  simp only [Iso.trans_hom,Category.assoc,Iso.inv_hom_id_assoc]
  exact congrArg (fun g => (P.isoLeftDerivedObj (tensorS f) 1).hom ≫ g)
    ((toShort R).hom.naturality (chainAction f P s))

theorem action (s : S) :
    torAction f s X ≫ (baseChange f P).hom =
      (baseChange f P).hom ≫ (res f).map (multiply s (extended f X)) := by
  have z : (baseChange f P).hom = (tensorIso f P).hom ≫
      ((baseShort f P).mapHomologyIso (res f)).hom ≫
        (res f).map (endpointIso f P).inv := by
    simp only [baseChange,shortIso,Iso.trans_hom,Functor.mapIso_hom,Iso.refl_hom,
      Iso.symm_hom]
    rw [(ShortComplex.homologyFunctor (ModuleCat.{u} R)).map_id (tensorShort f P)]
    erw [Category.id_comp]
  have nat := (scalarNat f s).naturality (endpointIso f P).inv
  rw [z,←Category.assoc,on_tensor,on_short,ShortComplex.homologyMap_mapNatTrans]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [←nat]
  rfl
include P in
theorem action_zero (s : S) :
    torAction f s X = 0 ↔ AToricHomologyTest419.kills s (𝟙 (extended f X)) := by
  rw [← cancel_mono (baseChange f P).hom,action f P,zero_comp]
  have e : (baseChange f P).hom ≫ (res f).map (multiply s (extended f X)) = 0 ↔
      (res f).map (multiply s (extended f X)) = 0 := by
    constructor
    · intro h
      apply (cancel_epi (baseChange f P).hom).mp
      rw [h,comp_zero]
    intro h
    rw [h,comp_zero]
  refine e.trans ?_
  constructor
  · intro h x
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  intro h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact h x

#print axioms action_zero
#print axioms action
end EvenBase419

