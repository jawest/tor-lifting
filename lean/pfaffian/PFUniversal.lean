import PFFrame
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.CommRing

namespace SmithJet.Pf
open CategoryTheory PowerSeries Finset
noncomputable section
set_option maxHeartbeats 480000
variable {R : Type} [CommRing R] {n r : ℕ}

/-- Only i<j entries are free, also in characteristic two. -/
def alt (n : ℕ) (D : ℕ → ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i<j then D i j else if j < i then -D j i else 0

def columns (n r : ℕ) (D : ℕ → ℕ → R) : Set (Fin n → R) :=
  {v | ∃ I : Finset ℕ, I.card=r+r+1 ∧ I ⊆ range n ∧ v=vec n r D I}

def rels (n r : ℕ) (D : ℕ → ℕ → R) :=
  Finsupp.linearCombination R (fun x : columns n r D => x.val)

theorem relRange (n r : ℕ) (D : ℕ → ℕ → R) :
    LinearMap.range (rels n r D)=cof n r D := by
  unfold rels
  rw [Finsupp.range_linearCombination,Subtype.range_coe];rfl

def segment (D : ℕ → ℕ → R) (ex : LinearMap.ker (alt n D).mulVecLin=cof n r D) :
    Segment R where
  P₀ := ModuleCat.of R (Fin n → R)
  P₁ := ModuleCat.of R (Fin n → R)
  P₂ := ModuleCat.of R (columns n r D →₀ R)
  X := ModuleCat.ofHom (alt n D).mulVecLin
  Y := ModuleCat.ofHom (rels n r D)
  p₀ := ModuleCat.projective_of_free (Pi.basisFun R (Fin n))
  p₁ := ModuleCat.projective_of_free (Pi.basisFun R (Fin n))
  p₂ := ModuleCat.projective_of_free Finsupp.basisSingleOne
  exact₁ := by
    intro v
    change v ∈ LinearMap.ker (alt n D).mulVecLin ↔ v ∈ LinearMap.range (rels n r D)
    rw [ex,relRange]

abbrev Poly (k : Type) [Field k] (n : ℕ) :=
  MvPolynomial {e : Ed // e.1 < e.2 ∧ e.2 < n} k

def generic (k : Type) [Field k] (n i j : ℕ) : Poly k n :=
  if h : i<j ∧ j<n then MvPolynomial.X ⟨(i,j),h⟩ else 0

def ideal (k : Type) [Field k] (n r : ℕ) : Ideal (Poly k n) :=
  Ideal.span {f | ∃ I : Finset ℕ, I.card=2*(r+1) ∧ I ⊆ range n ∧ f=pf (generic k n) (r+1) I}

abbrev RingPf (k : Type) [Field k] (n r : ℕ) := Poly k n ⧸ ideal k n r
def upper (k : Type) [Field k] (n r i j : ℕ) : RingPf k n r :=
  Ideal.Quotient.mk (ideal k n r) (generic k n i j)
abbrev modulePf (k : Type) [Field k] (n r : ℕ) :=
  ModuleCat.of (RingPf k n r) ((Fin n → RingPf k n r) ⧸
    LinearMap.range (alt n (upper k n r)).mulVecLin)

variable {N : ℕ} {a : ℕ → ℕ}
theorem pf_content {t : R} (c : ChainRing t N) (h : Valid N r a) (size : 2*r≤n)
    (p : ℕ) (hp : p≤N) :
    (∀ I : Finset ℕ, I.card=2*r → I ⊆ range n → t^p ∣ pf (form t a) r I) ↔
      p≤content N r a := by
  constructor
  · intro f
    have e := f _ (by rw [card_twice,card_range];omega) (twice_sub size)
    rw [pf_mates (card_range _)] at e
    apply le_min hp
    unfold pref
    by_contra nn
    have h0 := mul_dvd_mul_left (t^(N-p)) e
    rw [←pow_add,Nat.sub_add_cancel hp,c.nil,zero_dvd_iff,←pow_add,c.strict] at h0
    omega
  intro x I _ _
  by_cases ne : pf (form t a) r I=0
  · rw [ne]; exact dvd_zero _
  obtain ⟨s,card,rfl⟩ := pf_support ne
  rw [pf_mates card]
  exact pow_dvd_pow _ ((le_min_iff.mp x).2.trans (pref_min h.asc s card))

theorem universalTor {k : Type} [Field k] (ρ : RingPf k n r →+* ModT k N)
    (ex : LinearMap.ker (alt n (upper k n r)).mulVecLin=cof n r (upper k n r))
    (d : Frame ((segment (upper k n r) ex).row ρ) (cut N (X:k⟦X⟧)) N n r a) (h : Valid N r a) :
    let f := listLen N r a
    Nonempty ((((ModuleCat.extendScalars ρ).leftDerived 1).obj (modulePf k n r))
      ≃ₗ[ModT k N] Blocks (cut N (X:k⟦X⟧)) n f) ∧ Monotone f ∧
    (Arc k N n r a ↔ f (2*r)=content N r a) ∧
    (∀ p,Lifts k N n r a p ↔ f (2*r)=content N r a ∨ p≤horizon N r f) ∧
    (n%2=1 → f (n-1)=content N r a) := by
  dsimp only
  refine ⟨⟨comparison (segment (upper k n r) ex) ρ (d.pairs (truncation k N) h) (truncation k N) h⟩, ordered h,?_,?_,?_⟩
  · rw [(paired N r a r).1]; exact arc_test k d.size h
  · rw [(paired N r a r).1,horizon_eq];exact finite_test k d.size h
  intro odd_size
  have size := d.size
  rw [show n-1=2*(n/2) by omega]
  exact odd_readout h (by omega) (d.pad _ le_rfl)
end
end SmithJet.Pf
