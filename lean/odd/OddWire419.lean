import OddFiber419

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

local notation "H₀" => geom
local notation "Pₛ" => srcRes x₀ y₀ z₀ z₀ z₀ H₀.1 H₀.2.1 H₀.2.2.2
local notation "Pₜ" => tgtRes x₀ y₀ z₀ z₀ z₀ H₀.1 H₀.2.1 H₀.2.2.1
local notation "lift₁" => liftInc x₀ y₀ z₀ z₀ z₀ H₀.1 H₀.2.1 H₀.2.2.1 H₀.2.2.2
variable {Y : J} (h : p*(p-χ*Y)=0)

local notation "E" => ciso (jet h)

def srcFrame (i : ℕ) : (src h).X i ≅ F J :=
  E ≪≫ basis (below_plateau p χ Y p h) i

def tgtFrame (i : ℕ) : (tgt h).X i ≅ F J :=
  E ≪≫ basis (above_plateau p χ Y p h) i

theorem rawS (i : ℕ) :
    (src h).d (i+1) i ≫ (E).hom = (E).hom ≫ parity (below p χ Y p) (belowAdj p χ Y p) i := by
  change (scalar h).map ((Pₛ).complex.d (i+1) i) ≫ (E).hom = _
  have e : (Pₛ).complex.d (i+1) i = dif (π₀ x₀) (π₀ y₀) (π₀ (z₀*z₀)) (π₀ z₀) i :=
    ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q g₀))
      (dif (π₀ x₀) (π₀ y₀) (π₀ (z₀*z₀)) (π₀ z₀))
      (dif_square _ _ _ _ (fact g₀ x₀ y₀ (z₀*z₀) z₀ (rel_eq x₀ y₀ z₀ z₀ z₀))) i
  rw [e,dif,parity]
  split
  · rw [extend_signedOdd,map_mul π₀,map_mul,jetX,jetY,jetZ]
    simp only [mat,below,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [← neg_mul p p,← neg_mul p Y]
  · rw [extend_signedEven,map_mul π₀,map_mul,jetX,jetY,jetZ]
    simp only [mat,belowAdj,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [← neg_mul p χ,← neg_mul p p]

theorem rawT (i : ℕ) :
    (tgt h).d (i+1) i ≫ (E).hom = (E).hom ≫ parity (above p χ Y p) (aboveAdj p χ Y p) i := by
  change (scalar h).map ((Pₜ).complex.d (i+1) i) ≫ (E).hom = _
  have e : (Pₜ).complex.d (i+1) i = dif (π₀ x₀) (π₀ y₀) (π₀ z₀) (π₀ (z₀*z₀)) i :=
    ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q g₀))
      (dif (π₀ x₀) (π₀ y₀) (π₀ z₀) (π₀ (z₀*z₀)))
      (dif_square _ _ _ _ (fact g₀ x₀ y₀ z₀ (z₀*z₀) rfl)) i
  rw [e,dif,parity]
  split
  · rw [extend_signedOdd,map_mul π₀,map_mul,jetX,jetY,jetZ]
    simp only [mat,above,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [← neg_mul p Y]
  · rw [extend_signedEven,map_mul π₀,map_mul,jetX,jetY,jetZ]
    simp only [mat,aboveAdj,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [← neg_mul p χ]

theorem wireS (i : ℕ) :
    (src h).d (i+1) i ≫ (srcFrame h i).hom =
    (srcFrame h (i+1)).hom ≫ parity (diag 0 p) (diag p 0) i := by
  change _ ≫ ((E).hom ≫ (basis (below_plateau p χ Y p h) i).hom) =
    ((E).hom ≫ (basis (below_plateau p χ Y p h) (i+1)).hom) ≫ _
  rw [←Category.assoc,rawS,Category.assoc,basis_eq,Category.assoc]

theorem wireT (i : ℕ) :
    (tgt h).d (i+1) i ≫ (tgtFrame h i).hom =
    (tgtFrame h (i+1)).hom ≫ parity (diag (-p) 0) (diag 0 (-p)) i := by
  change _ ≫ ((E).hom ≫ (basis (above_plateau p χ Y p h) i).hom) =
    ((E).hom ≫ (basis (above_plateau p χ Y p h) (i+1)).hom) ≫ _
  rw [←Category.assoc,rawT,Category.assoc,basis_eq,Category.assoc]

theorem wireW :
    (φ h).τ₂ ≫ (tgtFrame h 1).hom =
    (srcFrame h 1).hom ≫ mat !![p-χ*Y,Y;-χ,1] := by
  have e := actual_derived_entries x₀ y₀ z₀ z₀ z₀ (jet h) H₀.1 H₀.2.1 H₀.2.2.1 H₀.2.2.2 1
  rw [jetZ] at e
  change (scalar h).map ((lift₁).f 1) ≫ (E).hom = (E).hom ≫ mat (diag p 1) at e
  change (scalar h).map ((lift₁).f 1) ≫ ((E).hom ≫ mat (upper Y)) =
    ((E).hom ≫ mat (lower χ)) ≫ _
  rw [←Category.assoc,e,Category.assoc,inc_eq,Category.assoc]

end OddBridge419

