import NDPeriod

namespace OddDerived
open CategoryTheory CategoryTheory.Limits AToricHomologyTest419
noncomputable section
variable {R B : Type} [CommRing R] [CommRing B] (ρ : R →+* B)
abbrev extF := ModuleCat.extendScalars.{0,0,0} ρ
abbrev tor := (extF ρ).leftDerived 1
def slice (B : Type) [CommRing B] :=
  HomologicalComplex.shortComplexFunctor' (ModuleCat B) (ComplexShape.down ℕ) 2 1 0
def via (B : Type) [CommRing B] :
    (HomologicalComplex.homologyFunctor (ModuleCat B) (ComplexShape.down ℕ) 1) ≅
      slice B ⋙ ShortComplex.homologyFunctor (ModuleCat B) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq';rfl) (by simp)

variable (P : Period R)
abbrev front := (extF ρ).mapHomologicalComplex (ComplexShape.down ℕ)
abbrev sc := (slice B).obj ((front ρ).obj P.chain)
def pre : (tor ρ).obj P.M ≅ (sc ρ P).homology :=
  P.res.isoLeftDerivedObj (extF ρ) 1 ≪≫ (via B).app ((front ρ).obj P.chain)

variable {P} {Q : Period R} (u : P.Map Q)
abbrev step := (slice B).map ((front ρ).map u.lift)
theorem natural₀ : (tor ρ).map u.base ≫ (pre ρ Q).hom =
    (pre ρ P).hom ≫ ShortComplex.homologyMap (step ρ u) := by
  have a := ProjectiveResolution.isoLeftDerivedObj_hom_naturality u.base P.res Q.res
    u.lift u.comm₀ (extF ρ) 1
  simp only [pre,Iso.trans_hom,←Category.assoc]
  rw [a,Category.assoc,Category.assoc]
  exact congrArg (fun f => (P.res.isoLeftDerivedObj (extF ρ) 1).hom ≫ f)
    ((via B).hom.naturality ((front ρ).map u.lift))

structure Chart (P : Period R) where
  V : ModuleCat.{0} B
  D : V ⟶ V
  E : V ⟶ V
  i : (extF ρ).obj P.V ≅ V
  d : (extF ρ).map P.d ≫ i.hom = i.hom ≫ D
  e : (extF ρ).map P.e ≫ i.hom = i.hom ≫ E

namespace Chart
variable {ρ} (C : Chart ρ P) (G : Chart ρ Q)
theorem square : C.E ≫ C.D=0 := by
  rw [←cancel_epi C.i.hom,←Category.assoc,←C.e,Category.assoc,←C.d,←Category.assoc,
    ←Functor.map_comp,show P.e ≫ P.d=0 from P.square 0,Functor.map_zero,zero_comp,comp_zero]

def row := ShortComplex.mk _ _ C.square

def change : sc ρ P ≅ C.row :=
  ShortComplex.isoMk C.i C.i C.i (by
    change C.i.hom ≫ C.E = (extF ρ).map (P.chain.d (1+1) 1) ≫ C.i.hom
    rw [show P.chain.d (1+1) 1=P.diff 1 from ChainComplex.of_d _ _ _ 1]
    exact C.e.symm) (by
    change C.i.hom ≫ C.D = (extF ρ).map (P.chain.d (0+1) 0) ≫ C.i.hom
    rw [show P.chain.d (0+1) 0=P.diff 0 from ChainComplex.of_d _ _ _ 0]
    exact C.d.symm)

abbrev Bdy := C.E.hom.range.comap (LinearMap.ker C.D.hom).subtype
abbrev H := ↥(LinearMap.ker C.D.hom) ⧸ C.Bdy

def rep : C.H →ₗ[B] C.row.homology :=
  C.Bdy.liftQ (cl C.row).hom (by
    intro v hv
    exact (cl_zero_iff C.row v).mpr hv)

theorem bij : Function.Bijective C.rep := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w
    obtain ⟨v,rfl⟩ := C.Bdy.mkQ_surjective w
    exact fun h => (Submodule.Quotient.mk_eq_zero _).mpr ((cl_zero_iff C.row v).mp h)
  intro w
  obtain ⟨v,rfl⟩ := cl_surj C.row w
  exact ⟨C.Bdy.mkQ v,rfl⟩

def eqv : ModuleCat.of B C.H ≅ C.row.homology :=
  (LinearEquiv.ofBijective _ C.bij).toModuleIso

def compare : ModuleCat.of B C.H ≅ (tor ρ).obj P.M :=
  C.eqv ≪≫ (ShortComplex.homologyFunctor (ModuleCat B)).mapIso C.change.symm ≪≫
    (pre ρ P).symm

def moved (u : P.Map Q) : C.row ⟶ G.row :=
  C.change.inv ≫ step ρ u ≫ G.change.hom

theorem natural (u : P.Map Q) (v : C.V ⟶ G.V)
    (hv : (extF ρ).map u.a ≫ G.i.hom=C.i.hom ≫ v)
    (w : C.H →ₗ[B] G.H)
    (hw : ∀ k : (LinearMap.ker C.D.hom), ∃ t : (LinearMap.ker G.D.hom),
        t.val=v k.val ∧ w (C.Bdy.mkQ k)=G.Bdy.mkQ t) :
    C.compare.hom ≫ (tor ρ).map u.base=ModuleCat.ofHom w ≫ G.compare.hom := by
  have e : (C.moved G u).τ₂=v := by
    change C.i.inv ≫ (extF ρ).map u.a ≫ G.i.hom=v
    rw [hv,Iso.inv_hom_id_assoc]
  have h : C.eqv.hom ≫ ShortComplex.homologyMap (C.moved G u)=
      ModuleCat.ofHom w ≫ G.eqv.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro k
    obtain ⟨k,rfl⟩ := C.Bdy.mkQ_surjective k
    obtain ⟨t,ht,hw⟩ := hw k
    change ShortComplex.homologyMap (C.moved G u) (cl C.row k)=G.rep (w (C.Bdy.mkQ k))
    rw [cl_map,hw]
    change cl G.row _=cl G.row t
    apply congrArg (fun y => cl G.row y)
    apply Subtype.ext
    exact (congrArg (fun f : C.V ⟶ G.V => f k.val) e).trans ht.symm
  let H := ShortComplex.homologyFunctor (ModuleCat B)
  change C.eqv.hom ≫ H.map (C.change.inv ≫ step ρ u ≫ G.change.hom)=_ at h
  rw [Functor.map_comp,Functor.map_comp] at h
  change (C.eqv.hom ≫ H.map C.change.inv ≫ (pre ρ P).inv) ≫ _ =
    ModuleCat.ofHom w ≫ G.eqv.hom ≫ H.map G.change.inv ≫ (pre ρ Q).inv
  rw [←cancel_mono (pre ρ Q).hom]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [natural₀,Iso.inv_hom_id_assoc]
  change C.eqv.hom ≫ H.map C.change.inv ≫ H.map (step ρ u) = _
  rw [←Category.assoc (ModuleCat.ofHom w),←h]
  simp only [Category.assoc,←Functor.map_comp,Iso.hom_inv_id,Category.comp_id]
end Chart
end
end OddDerived
