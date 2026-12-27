import NDPeriod
import VisQuotient
open CategoryTheory TensorProduct AToricScalar419 DFour DFour.Odd DFour.Odd.Vis
open scoped ChangeOfRings
namespace OddDerived
noncomputable section
variable {R B : Type} [CommRing R] [CommRing B] (ρ : R →+* B)

abbrev Two (A : Type) [CommRing A] := ModuleCat.of A (V A)
abbrev Quad (A : Type) [CommRing A] := ModuleCat.of A (Four A)
def quad : (ModuleCat.extendScalars ρ).obj (Quad R) ≃ₗ[B] Four B := by
  letI := ρ.toAlgebra
  exact (TensorProduct.prodRight R B B (V R) (V R)).trans
    ((coordinates ρ).prodCongr (coordinates ρ))

def fourIso : (ModuleCat.extendScalars ρ).obj (Quad R) ≅ Quad B :=
  (quad ρ).toModuleIso

def tv (v : V R) : V B := (ρ v.1,ρ v.2)
def qv (v : Four R) : Four B := (tv ρ v.1,tv ρ v.2)

theorem single (v : V R) :
    (ciso ρ).hom ((1:B)⊗ₜ[R,ρ]v)=tv ρ v := by
  change (ρ v.1*1,ρ v.2*1)=_
  simp [tv]

theorem double (v : Four R) :
    (fourIso ρ).hom ((1:B)⊗ₜ[R,ρ]v)=qv ρ v := by
  change ((ρ v.1.1*1,ρ v.1.2*1),(ρ v.2.1*1,ρ v.2.2*1))=_
  simp [qv,tv]

theorem mapTwoTwo (u : Two R ⟶ Two R) (w : Two B ⟶ Two B)
    (eq : ∀ v, tv ρ (u v)=w (tv ρ v)) :
    (ModuleCat.extendScalars ρ).map u ≫ (ciso ρ).hom=(ciso ρ).hom ≫ w := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro v
  change (ciso ρ).hom ((ModuleCat.extendScalars ρ).map u ((1:B)⊗ₜ[R,ρ]v))=
    w ((ciso ρ).hom ((1:B)⊗ₜ[R,ρ]v))
  rw [ModuleCat.ExtendScalars.map_tmul,single,single]
  exact eq v

theorem mapTwoQuad (u : Two R ⟶ Quad R) (w : Two B ⟶ Quad B)
    (eq : ∀ v, qv ρ (u v)=w (tv ρ v)) :
    (ModuleCat.extendScalars ρ).map u ≫ (fourIso ρ).hom=(ciso ρ).hom ≫ w := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro v
  change (fourIso ρ).hom ((ModuleCat.extendScalars ρ).map u ((1:B)⊗ₜ[R,ρ]v))=
    w ((ciso ρ).hom ((1:B)⊗ₜ[R,ρ]v))
  rw [ModuleCat.ExtendScalars.map_tmul,double,single]
  exact eq v

theorem mapQuadTwo (u : Quad R ⟶ Two R) (w : Quad B ⟶ Two B)
    (eq : ∀ v, tv ρ (u v)=w (qv ρ v)) :
    (ModuleCat.extendScalars ρ).map u ≫ (ciso ρ).hom=(fourIso ρ).hom ≫ w := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro v
  change (ciso ρ).hom ((ModuleCat.extendScalars ρ).map u ((1:B)⊗ₜ[R,ρ]v))=
    w ((fourIso ρ).hom ((1:B)⊗ₜ[R,ρ]v))
  rw [ModuleCat.ExtendScalars.map_tmul,single,double]
  exact eq v

theorem mapQuadQuad (u : Quad R ⟶ Quad R) (w : Quad B ⟶ Quad B)
    (eq : ∀ v, qv ρ (u v)=w (qv ρ v)) :
    (ModuleCat.extendScalars ρ).map u ≫ (fourIso ρ).hom=(fourIso ρ).hom ≫ w := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro v
  change (fourIso ρ).hom ((ModuleCat.extendScalars ρ).map u ((1:B)⊗ₜ[R,ρ]v))=
    w ((fourIso ρ).hom ((1:B)⊗ₜ[R,ρ]v))
  rw [ModuleCat.ExtendScalars.map_tmul,double,double]
  exact eq v
end
end OddDerived
