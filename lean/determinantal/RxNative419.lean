import RxResolution419
import RxCells419
noncomputable section
namespace Rect419
open CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {R B : Type} [CommRing R] [CommRing B]
open Det419 (change coordinates ciso coords sh via)
variable (A : Mat R) (d : Small A) (f : R →+* B)

theorem natural {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
    (X : Matrix α β R) :
    (change f).map (mat X) ≫ (ciso f α).hom = (ciso f β).hom ≫ mat (X.map f) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change coordinates f α ((ModuleCat.extendScalars f).map (mat X) ((1:B)⊗ₜ[R,f]x)) =
    (X.map f) *ᵥ coordinates f β ((1:B)⊗ₜ[R,f]x)
  rw [ModuleCat.ExtendScalars.map_tmul, coords, coords]
  exact funext (f.map_mulVec X x)

abbrev Tor1 := ((change f).leftDerived 1).obj (presented (pair A d))

def model := (sh B).obj (((change f).mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex (pair A d)))

def baseIso (Y : Mat B) (eq : A.map f=Y) (dy : Small Y) :
    model A d f ≅ pair Y dy := by
  refine ShortComplex.isoMk (ciso f Idx) (ciso f J) (ciso f I) ?_ ?_
  · change (ciso f Idx).hom ≫ mat (rel Y) = (change f).map ((complex (pair A d)).d 2 1) ≫ (ciso f J).hom
    have e : (complex (pair A d)).d 2 1=mat (rel A) := by simp [complex,pair]
    rw [e,natural,map_rel,eq]
  · change (ciso f J).hom ≫ mat Y = (change f).map ((complex (pair A d)).d 1 0) ≫ (ciso f I).hom
    have e : (complex (pair A d)).d 1 0=mat A := by simp [complex,pair]
    rw [e,natural,eq]

def compareTor (h : (pair A d).Exact) (Y : Mat B) (eq : A.map f=Y) (dy : Small Y) :
    Tor1 A d f ≅ (pair Y dy).homology := by
  letI : Projective (pair A d).X₁ := ModuleCat.projective_of_free (Pi.basisFun R Idx)
  letI : Projective (pair A d).X₂ := ModuleCat.projective_of_free (Pi.basisFun R J)
  letI : Projective (pair A d).X₃ := ModuleCat.projective_of_free (Pi.basisFun R I)
  exact (resolution _ h).isoLeftDerivedObj (change f) 1 ≪≫
    (via B).app (((change f).mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex (pair A d))) ≪≫
    ShortComplex.homologyMapIso (baseIso A d f Y eq dy)
end Rect419
