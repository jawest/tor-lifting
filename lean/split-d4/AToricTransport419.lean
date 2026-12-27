import AToricScalar419
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective

namespace AToricTransport419
open CategoryTheory CategoryTheory.Limits TensorProduct AToricScalar419
open scoped ChangeOfRings
universe u
variable {C B : Type u} [CommRing C] [CommRing B] (f : C →+* B)
noncomputable instance extendAdditive : (ModuleCat.extendScalars.{u,u,u} f).Additive := by
  letI : (ModuleCat.extendScalars.{u,u,u} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (ModuleCat.extendScalars.{u,u,u} f)
  exact Functor.additive_of_preservesBinaryBiproducts _

variable (d : ℕ → (F C ⟶ F C))

noncomputable def transported (n : ℕ) : F B ⟶ F B :=
  (ciso f).inv ≫ (ModuleCat.extendScalars f).map (d n) ≫ (ciso f).hom

theorem transported_matrix (n : ℕ) (a b c e : C) (h : d n = matrix a b c e) :
    transported f d n = matrix (f a) (f b) (f c) (f e) := by
  rw [transported,h,extend_matrix]
  simp

variable (sq : ∀ n, d (n+1) ≫ d n = 0)
include sq in
theorem transport_square (n : ℕ) :
    transported f d (n+1) ≫ transported f d n = 0 := by
  simp only [transported, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, sq, Functor.map_zero, zero_comp, comp_zero]

noncomputable def explicit : ChainComplex (ModuleCat B) ℕ :=
  ChainComplex.of (fun _ => F B) (transported f d) (transport_square f d sq)

noncomputable def complexComparison :
    ((ModuleCat.extendScalars f).mapHomologicalComplex _).obj
      (ChainComplex.of (fun _ => F C) d sq) ≅ explicit f d sq :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => ciso f) (by
    intro i j hij
    change j+1 = i at hij
    subst i
    change (ciso f).hom ≫ (explicit f d sq).d (j + 1) j =
      (ModuleCat.extendScalars f).map ((ChainComplex.of (fun _ => F C) d sq).d (j+1) j) ≫ (ciso f).hom
    have e := ChainComplex.of_d (fun _ => F B) (transported f d) (transport_square f d sq) j
    change (ciso f).hom ≫
        (ChainComplex.of (fun _ => F B) (transported f d) (transport_square f d sq)).d (j+1) j =
      (ModuleCat.extendScalars f).map ((ChainComplex.of (fun _ => F C) d sq).d (j+1) j) ≫ (ciso f).hom
    rw [e,ChainComplex.of_d,transported]
    simp)

noncomputable def derivedComparison {X : ModuleCat C} (P : ProjectiveResolution X)
    (hP : P.complex = ChainComplex.of (fun _ => F C) d sq) (n : ℕ) :
    ((ModuleCat.extendScalars f).leftDerived n).obj X ≅
      (HomologicalComplex.homologyFunctor (ModuleCat B) _ n).obj (explicit f d sq) :=
  P.isoLeftDerivedObj (ModuleCat.extendScalars f) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat B) _ n).mapIso
      (((ModuleCat.extendScalars f).mapHomologicalComplex _).mapIso (eqToIso hP) ≪≫
        complexComparison f d sq)

#print axioms transported_matrix
#print axioms complexComparison
#print axioms derivedComparison
end AToricTransport419
