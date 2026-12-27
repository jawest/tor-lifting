import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Tactic.Ring

namespace AToricScalar419
open CategoryTheory TensorProduct
open scoped ChangeOfRings
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

abbrev F (R : Type*) [CommRing R] := ModuleCat.of R (R × R)

noncomputable def coordinates : (ModuleCat.extendScalars f).obj (F R) ≃ₗ[S] F S := by
  letI := f.toAlgebra
  exact (TensorProduct.prodRight R S S R R).trans
    ((AlgebraTensorModule.rid R S S).prodCongr (AlgebraTensorModule.rid R S S))

@[simp] theorem coordinates_tmul (s : S) (p : R × R) :
    coordinates f (s⊗ₜ[R,f]p) = (f p.1*s,f p.2*s) := by
  rfl

noncomputable def ciso : (ModuleCat.extendScalars f).obj (F R) ≅ F S where
  hom := ModuleCat.ofHom (coordinates f).toLinearMap
  inv := ModuleCat.ofHom (coordinates f).symm.toLinearMap
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact (coordinates f).symm_apply_apply
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact (coordinates f).apply_symm_apply

noncomputable def matrix (a b c d : R) : F R ⟶ F R := ModuleCat.ofHom {
  toFun p := (a*p.1+b*p.2,c*p.1+d*p.2)
  map_add' := by intros p q; apply Prod.ext <;> simp <;> ring
  map_smul' := by intros z p; apply Prod.ext <;> simp [smul_eq_mul] <;> ring }

theorem extend_matrix (a b c d : R) :
    (ModuleCat.extendScalars f).map (matrix a b c d) ≫ (ciso f).hom =
      (ciso f).hom ≫ matrix (f a) (f b) (f c) (f d) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro p
  change coordinates f ((ModuleCat.extendScalars f).map (matrix a b c d)
    ((1 : S)⊗ₜ[R,f]p)) = matrix (f a) (f b) (f c) (f d) (coordinates f ((1 : S)⊗ₜ[R,f]p))
  rw [ModuleCat.ExtendScalars.map_tmul,coordinates_tmul,coordinates_tmul]
  change (f (a*p.1+b*p.2)*1,f (c*p.1+d*p.2)*1) =
    (f a*(f p.1*1)+f b*(f p.2*1),f c*(f p.1*1)+f d*(f p.2*1))
  simp

theorem extend_signedOdd (x y a b : R) :
    (ModuleCat.extendScalars f).map (matrix (-a) (-y) x b) ≫ (ciso f).hom =
      (ciso f).hom ≫ matrix (-f a) (-f y) (f x) (f b) := by
  simpa using extend_matrix f (-a) (-y) x b

theorem extend_signedEven (x y a b : R) :
    (ModuleCat.extendScalars f).map (matrix b y (-x) (-a)) ≫ (ciso f).hom =
      (ciso f).hom ≫ matrix (f b) (f y) (-f x) (-f a) := by
  simpa using extend_matrix f b y (-x) (-a)

theorem extend_diag (a b : R) :
    (ModuleCat.extendScalars f).map (matrix a 0 0 b) ≫ (ciso f).hom =
      (ciso f).hom ≫ matrix (f a) 0 0 (f b) := by
  simpa using extend_matrix f a 0 0 b

#print axioms coordinates
#print axioms coordinates_tmul
#print axioms ciso
#print axioms extend_matrix
#print axioms extend_signedOdd
#print axioms extend_signedEven
#print axioms extend_diag
end AToricScalar419
