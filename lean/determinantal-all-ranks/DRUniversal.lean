import DRMain
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.CommRing

namespace SmithJet
open CategoryTheory PowerSeries
noncomputable section
set_option maxHeartbeats 1000000
variable {R : Type} [CommRing R] {m n r : ℕ}

def columns (D : Matrix (Fin m) (Fin n) R) (r : ℕ) : Set (Fin n → R) :=
  {v | ∃ (I : Fin r → Fin m) (J : Fin r → Fin n) (j : Fin n),
    Function.Injective I ∧ Function.Injective J ∧ (∀ i,J i≠j) ∧ v=signed D I J j}

def relations (D : Matrix (Fin m) (Fin n) R) (r : ℕ) :=
  Finsupp.linearCombination R (fun x : columns D r => x.val)

theorem relRange (D : Matrix (Fin m) (Fin n) R) (r : ℕ) :
    LinearMap.range (relations D r)=cofs D r := by
  unfold relations
  rw [Finsupp.range_linearCombination,Subtype.range_coe]
  rfl

def presentation (D : Matrix (Fin m) (Fin n) R) (ex : LinearMap.ker D.mulVecLin=cofs D r) :
    Segment R where
  P₀ := ModuleCat.of R (Fin m → R)
  P₁ := ModuleCat.of R (Fin n → R)
  P₂ := ModuleCat.of R (columns D r →₀ R)
  X := ModuleCat.ofHom D.mulVecLin
  Y := ModuleCat.ofHom (relations D r)
  p₀ := ModuleCat.projective_of_free (Pi.basisFun R (Fin m))
  p₁ := ModuleCat.projective_of_free (Pi.basisFun R (Fin n))
  p₂ := ModuleCat.projective_of_free Finsupp.basisSingleOne
  exact₁ := by
    intro v
    change v ∈ LinearMap.ker D.mulVecLin ↔ v ∈ LinearMap.range (relations D r)
    rw [ex,relRange]

abbrev Poly (k : Type) [Field k] (m n : ℕ) := MvPolynomial (Fin m × Fin n) k
def generic (k : Type) [Field k] (m n : ℕ) : Matrix (Fin m) (Fin n) (Poly k m n) :=
  Matrix.of fun i j => MvPolynomial.X (i,j)
def minors (k : Type) [Field k] (m n r : ℕ) : Ideal (Poly k m n) :=
  Ideal.span {f | ∃ (I : Fin (r+1) → Fin m) (J : Fin (r+1) → Fin n),
    Function.Injective I ∧ Function.Injective J ∧ f=((generic k m n).submatrix I J).det}
abbrev DetRing (k : Type) [Field k] (m n r : ℕ) := Poly k m n ⧸ minors k m n r
def universal (k : Type) [Field k] (m n r : ℕ) : Matrix (Fin m) (Fin n) (DetRing k m n r) :=
  (generic k m n).map (Ideal.Quotient.mk (minors k m n r))

abbrev universalCoker (k : Type) [Field k] (m n r : ℕ) :=
  ModuleCat.of (DetRing k m n r) ((Fin m → DetRing k m n r) ⧸
    LinearMap.range (universal k m n r).mulVecLin)

theorem universalTor {k : Type} [Field k] {a : ℕ → ℕ} {N : ℕ}
    (ρ : DetRing k m n r →+* ModT k N)
    (ex : LinearMap.ker (universal k m n r).mulVecLin=cofs (universal k m n r) r)
    (d : Frame ((presentation (universal k m n r) ex).row ρ) (cut N (X:k⟦X⟧)) N m n r a) (h : Valid N r a) :
    Nonempty ((((ModuleCat.extendScalars ρ).leftDerived 1).obj (universalCoker k m n r))
      ≃ₗ[ModT k N] Blocks (cut N (X:k⟦X⟧)) n (len N r a)) ∧
    (Arc k N m n r a ↔ len N r a r=content N r a) ∧
    (∀ p, Lifts k N m n r a p ↔ len N r a r=content N r a ∨ p≤bound N r a) ∧
    (m<n → len N r a (n-1)=content N r a) := by
  have res := detector _ ρ d h
  exact ⟨res.1,res.2.2.2⟩
end
end SmithJet
