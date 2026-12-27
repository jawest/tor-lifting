import NDNatural

namespace OddDerived
open DFour DFour.Orders DFour.Odd DFour.Odd.Vis CategoryTheory
noncomputable section
variable {R B : Type} [CommRing R] [CommRing B] {x y z u : R}

structure Diagram (B : Type) [CommRing B] where
  P : ModuleCat.{0} B
  M : ModuleCat.{0} B
  f : P →ₗ[B] M
  g : M →ₗ[B] P
  t : M →ₗ[B] M

def derived (h : Good x y z u) (ρ : R →+* B) : Diagram B where
  P := (tor ρ).obj (ModuleCat.of R (I₁ x z))
  M := (tor ρ).obj (ModuleCat.of R (M₂ x y z u))
  f := ((tor ρ).map h.forward.base).hom
  g := ((tor ρ).map h.back.base).hom
  t := ((tor ρ).map h.tau.base).hom

def Matches (D : Diagram B) (X Y Z U : B) :=
  ∃ (i : H X Z (Y^2-Z*U^2) ≃ₗ[B] D.P) (j : mh X Y Z U ≃ₗ[B] D.M),
    (∀ v, j (fh X Y Z U v)=D.f (i v)) ∧ (∀ v, i (gh X Y Z U v)=D.g (j v)) ∧
    (∀ v, j (th X Y Z U v)=D.t (j v))

theorem realizes (h : Good x y z u) (ρ : R →+* B) :
    Matches (derived h ρ) (ρ x) (ρ y) (ρ z) (ρ u) := by
  refine ⟨(h.iIso ρ).toLinearEquiv,(h.mIso ρ).toLinearEquiv,?_,?_,?_⟩
  · exact fun v => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h.f_natural ρ).symm) v
  · exact fun v => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h.g_natural ρ).symm) v
  exact fun v => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h.t_natural ρ).symm) v

namespace Matches
variable {D : Diagram B} {X Y Z U : B} (h : Matches D X Y Z U)
include h
theorem route (t : B) (l q i : ℕ) :
    Route D.f D.t D.g (t^l) (t^q) (t^i) ↔ Relay X Y Z U t l q i := by
  obtain ⟨a,b,f,g,w⟩ := h
  rw [quotient_route]
  exact (carry a b f w g _ _ _).symm

theorem widths (t : B) :
    ((∀ v : D.P, t • v=0) ↔ Short X Z (Y^2-Z*U^2) t) ∧
    ((∀ v : D.M, t • v=0) ↔ ShortM X Y Z U t) ∧
    ((∀ v, t • D.f v=0) ↔ Silent X Y Z U t) := by
  obtain ⟨a,b,f,_,_⟩ := h
  refine ⟨?_,?_,?_⟩
  · rw [a.surjective.forall]
    simp only [Short,←map_smul,EmbeddingLike.map_eq_zero_iff]
  · rw [b.surjective.forall]
    simp only [ShortM,←map_smul,EmbeddingLike.map_eq_zero_iff]
  rw [a.surjective.forall]
  simp only [Silent,←f,←map_smul,EmbeddingLike.map_eq_zero_iff]

theorem nonzero :
    (D.f≠0 ↔ fh X Y Z U≠0) ∧ (D.g≠0 ↔ gh X Y Z U≠0) ∧ (D.t≠0 ↔ th X Y Z U≠0) := by
  obtain ⟨a,b,f,g,w⟩ := h
  refine ⟨?_,?_,?_⟩
  · rw [Ne,Ne,LinearMap.ext_iff,LinearMap.ext_iff,a.surjective.forall]
    simp only [←f,LinearMap.zero_apply,EmbeddingLike.map_eq_zero_iff]
  · rw [Ne,Ne,LinearMap.ext_iff,LinearMap.ext_iff,b.surjective.forall]
    simp only [←g,LinearMap.zero_apply,EmbeddingLike.map_eq_zero_iff]
  rw [Ne,Ne,LinearMap.ext_iff,LinearMap.ext_iff,b.surjective.forall]
  simp only [←w,LinearMap.zero_apply,EmbeddingLike.map_eq_zero_iff]
end Matches
end
end OddDerived
