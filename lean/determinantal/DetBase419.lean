import DetExact419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

variable (f : R →+* B)
abbrev change := ModuleCat.extendScalars.{0,0,0} f
def coordinates (ι : Type) [DecidableEq ι] [Fintype ι] :
    (change f).obj (Space ι R) ≃ₗ[B] (ι → B) := by
  letI := f.toAlgebra
  exact TensorProduct.piScalarRight R B B ι

theorem coords (x : ι → R) : coordinates f ι ((1:B)⊗ₜ[R,f]x)=f ∘ x := by
  have e : coordinates f ι ((1:B)⊗ₜ[R,f]x) = (fun i => f (x i) * 1) := rfl
  simpa [Function.comp_def] using e

def ciso (ι : Type) [DecidableEq ι] [Fintype ι] :
    (change f).obj (Space ι R) ≅ Space ι B where
  hom := ModuleCat.ofHom (coordinates f ι).toLinearMap
  inv := ModuleCat.ofHom (coordinates f ι).symm.toLinearMap
  hom_inv_id := by apply ModuleCat.hom_ext;exact LinearMap.ext (coordinates f ι).symm_apply_apply
  inv_hom_id := by apply ModuleCat.hom_ext;exact LinearMap.ext (coordinates f ι).apply_symm_apply

theorem natural (A : Matrix ι ι R) :
    (change f).map (action A) ≫ (ciso f ι).hom = (ciso f ι).hom ≫ action (A.map f) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change coordinates f ι ((ModuleCat.extendScalars f).map (action A) ((1:B)⊗ₜ[R,f]x)) =
    (A.map f) *ᵥ coordinates f ι ((1:B)⊗ₜ[R,f]x)
  rw [ModuleCat.ExtendScalars.map_tmul, coords, coords]
  exact funext (f.map_mulVec A x)

def pair (A : Matrix ι ι B) (h : A.det=0) : ShortComplex (ModuleCat B) :=
  ShortComplex.mk (action A.adjugate) (action A) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change A *ᵥ A.adjugate *ᵥ v = 0
    rw [mulVec_mulVec,A.mul_adjugate,h,zero_smul,zero_mulVec])
end Det419
