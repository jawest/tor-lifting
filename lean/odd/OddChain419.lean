import OddWire419

noncomputable section
namespace OddBridge419
open CategoryTheory CategoryTheory.Limits
open AToricScalar419 OddCentral419 OddThreshold419
set_option maxHeartbeats 650000
open AToricAdjacentTor419 AToricFixed419 AToricAdjacentChain419 AToricHomologyTest419
open OddLengthSeven419
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "K" => ZMod 2
local notation "J" => OddLengthSeven419.B K
local notation "τ" => OddLengthSeven419.t K
local notation "p" => OddThreshold419.z τ
local notation "χ" => OddThreshold419.ux τ
local notation "x₀" => AToricPeriodicExact419.Xc K
local notation "y₀" => AToricPeriodicExact419.Yc K
local notation "z₀" => AToricPeriodicExact419.Zc K
local notation "g₀" => AToricPeriodicExact419.rel x₀ y₀ z₀ (z₀*z₀)
local notation "π₀" => fixedMk g₀


section
variable {R : Type} [CommRing R] (A B : ChainComplex (ModuleCat R) ℕ)
    (u : ∀ i, A.X i ≅ F R) (v : ∀ i, B.X i ≅ F R) (d : ℕ → (F R ⟶ F R))
    (hu : ∀ i, A.d (i+1) i ≫ (u i).hom = (u (i+1)).hom ≫ d i)
    (hv : ∀ i, B.d (i+1) i ≫ (v i).hom = (v (i+1)).hom ≫ d i)

include hu hv in
def identify : A ≅ B :=
  HomologicalComplex.Hom.isoOfComponents (fun i => u i ≪≫ (v i).symm) (by
    intro i j hij
    change j+1=i at hij
    subst i
    apply (cancel_mono (v j).hom).mp
    simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,hv, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id,Category.comp_id,hu])

end

def sameSource : src good ≅ src bad :=
  identify _ _ (srcFrame good) (srcFrame bad) _ (wireS good) (wireS bad)

def sameTarget : tgt good ≅ tgt bad :=
  identify _ _ (tgtFrame good) (tgtFrame bad) _ (wireT good) (wireT bad)

end OddBridge419

