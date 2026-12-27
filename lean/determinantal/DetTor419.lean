import DetBlock419
import DetSmith419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

open AToricJetSpecialize419 AToricPlateauRing419
variable (k : Type) [Field k] (N : ℕ) (a : ι → ℕ)
local notation "J" => D k N
local notation "τ" => t k N

local instance jetAlg : Algebra k J := ((jetMk k N).comp Polynomial.C).toAlgebra
variable (Y : Matrix ι ι (D k N)) (d : Y.det=0)
abbrev Tor := torOne (generic k ι) (point k Y d)

def classify (P Q : (Matrix ι ι J)ˣ) (e : Y=P.val*diagJet k N a*Q.val)
    (cap : ∀ i,a i≤N) (h : N≤∑i,a i) :
    Tor k N Y d ≅ blocks k N (len N a) :=
  compareTor (generic k ι) (point k Y d) (generic_regular k ι) Y (specialize k Y d) d ≪≫
    ShortComplex.homologyMapIso (smithIso Y (diagJet k N a) d (det_diag k N a h) P Q e) ≪≫
    blockIso k N a cap h

def diagClassify (cap : ∀ i,a i≤N) (h : N≤∑i,a i) :
    Tor k N (diagJet k N a) (det_diag k N a h) ≅ blocks k N (len N a) :=
  classify k N a (diagJet k N a) (det_diag k N a h) 1 1 (by simp) cap h

def sameTor (b : ι → ℕ) (cap : ∀ i,a i≤N) (h : N≤∑i,a i)
    (cap' : ∀ i,b i≤N) (h' : N≤∑i,b i) (e : len N a=len N b) :
    Tor k N (diagJet k N a) (det_diag k N a h) ≅
    Tor k N (diagJet k N b) (det_diag k N b h') :=
  diagClassify k N a cap h ≪≫ eqToIso (congrArg (blocks k N) e) ≪≫ (diagClassify k N b cap' h').symm
end Det419
