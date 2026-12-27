import SYGeo
import SYTrunc
import DRUniversal
namespace SmithJet.Sym
open CategoryTheory Matrix PowerSeries
noncomputable section
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R] {k : Type} [Field k] {N m n r : ℕ} {a : ℕ → ℕ}

/-- Two actual derived objects, evaluated at rho and the same map followed
by coefficient restriction. No tensoring of the first homology object. -/
def Read (M : ModuleCat.{0} R) (ρ : R →+* ModT k N) (n : ℕ) (f : ℕ → ℕ) :=
  Nonempty ((((ModuleCat.extendScalars ρ).leftDerived 1).obj M) ≃ₗ[ModT k N]
    Blocks (cut N (X:k⟦X⟧)) n f)

def Two (M : ModuleCat.{0} R) (ρ : R →+* ModT k N) (n : ℕ) (f g : ℕ → ℕ) :=
  Read M ρ n f ∧ Read M ((down k N).comp ρ) n g ∧ Monotone f ∧ Monotone g

structure Frames (s : Segment R) (ρ : R →+* ModT k N) (m n r : ℕ) (a : ℕ → ℕ) where
  now : Frame (s.row ρ) (cut N (X:k⟦X⟧)) N m n r a
  prev : Frame (s.row ((down k N).comp ρ)) (cut (N-1) (X:k⟦X⟧)) (N-1) m n r (chop (N-1) a)

theorem readings (s : Segment R) (ρ : R →+* ModT k N) (d : Frames s ρ m n r a)
    (h : Valid N r a) :
    Two s.M ρ n (len N r a) (len (N-1) r (chop (N-1) a)) :=
  ⟨⟨computed s ρ d.now (truncation k N) h⟩,⟨computed s _ d.prev
     (truncation k (N-1)) (previous h)⟩,h.ordered,(previous h).ordered⟩

theorem ordinaryTor (ρ : DetRing k m n r →+* ModT k N)
    (ex : LinearMap.ker (universal k m n r).mulVecLin=cofs (universal k m n r) r)
    (d : Frames (presentation (universal k m n r) ex) ρ m n r a)
    (s : Normal a ((universal k m n r).map ρ)) (h : Valid N r a) :
    let f := len N r a
    let g := len (N-1) r (chop (N-1) a)
    let A := (universal k m n r).map ρ
    Two (universalCoker k m n r) ρ n f g ∧
    (Arc A r ↔ Pass N r f g) ∧ (∀ p,Lift A r p ↔ Pass N r f g ∨ p≤horizon N r f) :=
  ⟨readings (presentation (universal k m n r) ex) ρ d h,
    two_readings s h d.now.hm d.now.hn⟩

abbrev SymPoly (k : Type) [Field k] (n : ℕ) :=
  MvPolynomial {u : Fin n × Fin n // u.1 ≤ u.2} k

def genericSym (k : Type) [Field k] (n : ℕ) : Mat n n (SymPoly k n) :=
  Matrix.of (fun i j => MvPolynomial.X ⟨(min i j,max i j),min_le_max⟩)

def symMinors (k : Type) [Field k] (n r : ℕ) : Ideal (SymPoly k n) :=
  Ideal.span {f | ∃ (I J : Fin (r+1) → Fin n),
    Function.Injective I ∧ Function.Injective J ∧ f=((genericSym k n).submatrix I J).det}

abbrev SymRing (k : Type) [Field k] (n r : ℕ) := SymPoly k n ⧸ symMinors k n r

def Y (k : Type) [Field k] (n r : ℕ) : Mat n n (SymRing k n r) :=
  (genericSym k n).map (Ideal.Quotient.mk (symMinors k n r))

theorem symmetric (k : Type) [Field k] (n r : ℕ) : (Y k n r)ᵀ=Y k n r := by
  apply Matrix.ext
  intro i j
  simp only [Y,genericSym,transpose_apply,Matrix.map_apply,of_apply,min_comm j i,max_comm j i]

abbrev symCoker (k : Type) [Field k] (n r : ℕ) :=
  ModuleCat.of (SymRing k n r) ((Fin n → SymRing k n r) ⧸ LinearMap.range (Y k n r).mulVecLin)

theorem symmetricTor (ρ : SymRing k n r →+* ModT k N)
    (ex : LinearMap.ker (Y k n r).mulVecLin=cofs (Y k n r) r)
    (d : Frames (presentation (Y k n r) ex) ρ n n r a)
    (s : Normal a ((Y k n r).map ρ)) (h : Valid N r a) :
    let f := len N r a
    let g := len (N-1) r (chop (N-1) a)
    let A := (Y k n r).map ρ
    Two (symCoker k n r) ρ n f g ∧
    (SymArc A r ↔ Pass N r f g) ∧
    (∀ p,SymLift A r p ↔ Pass N r f g ∨ p≤horizon N r f) ∧
    (SymArc A r ↔ f r=content N r a) :=
  ⟨readings (presentation (Y k n r) ex) ρ d h,
    sym_readings s h d.now.hn (congrArg (fun Z : Mat n n (SymRing k n r) => Z.map ρ)
      (symmetric k n r))⟩

theorem same_evaluation {A : Mat m n R} (ρ : R →+* ModT k N)
    (s : Normal a (A.map ρ)) : Nonempty (Normal (chop (N-1) a) (A.map ((down k N).comp ρ))) :=
  ⟨s.restrict⟩
end
end SmithJet.Sym
