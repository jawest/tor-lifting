import SeriesFiber419

noncomputable section
namespace OddSeries419
open CategoryTheory CategoryTheory.Limits
open AToricScalar419 OddCentral419 OddThreshold419
open OddBridge419 (mat basis parity basis_eq inc_eq identify source_test arrow_test)
open AToricAdjacentTor419 AToricFixed419 AToricAdjacentChain419 AToricHomologyTest419
set_option maxHeartbeats 210000
variable {k : Type} [Field k] {N i : ℕ}
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N
local notation "x₀" => AToricPeriodicExact419.Xc k
local notation "y₀" => AToricPeriodicExact419.Yc k
local notation "z₀" => AToricPeriodicExact419.Zc k
local notation "a₀" => z₀^i
local notation "g₀" => AToricPeriodicExact419.rel x₀ y₀ a₀ (z₀*a₀)
local notation "π₀" => fixedMk g₀
local notation "H₀" => geom (k:=k) (i:=i)
local notation "Pₛ" => srcRes x₀ y₀ a₀ a₀ z₀ H₀.1 H₀.2.1 H₀.2.2.2
local notation "Pₜ" => tgtRes x₀ y₀ a₀ a₀ z₀ H₀.1 H₀.2.1 H₀.2.2.1
local notation "lift₁" => liftInc x₀ y₀ a₀ a₀ z₀ H₀.1 H₀.2.1 H₀.2.2.1 H₀.2.2.2
variable {Z X Y : AToricJetSpecialize419.D k N}
local notation "p" => Z^i
variable (h : Z^i*(Z-X*Y)=0)
local notation "E" => ciso (jet h)

def srcFrame (n : ℕ) : (src h).X n ≅ F J :=
  E ≪≫ basis (below_plateau p X Y Z h) n

def tgtFrame (n : ℕ) : (tgt h).X n ≅ F J :=
  E ≪≫ basis (above_plateau p X Y Z h) n

theorem rawS (n : ℕ) :
    (src h).d (n+1) n ≫ (E).hom = (E).hom ≫ parity (below p X Y Z) (belowAdj p X Y Z) n := by
  change (scalar h).map ((Pₛ).complex.d (n+1) n) ≫ (E).hom = _
  have e : (Pₛ).complex.d (n+1) n = dif (π₀ x₀) (π₀ y₀) (π₀ (z₀*a₀)) (π₀ a₀) n :=
    ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q g₀))
      (dif (π₀ x₀) (π₀ y₀) (π₀ (z₀*a₀)) (π₀ a₀))
      (dif_square _ _ _ _ (fact g₀ x₀ y₀ (z₀*a₀) a₀ (rel_eq x₀ y₀ a₀ a₀ z₀))) n
  rw [e,dif,parity]
  split
  · rw [extend_signedOdd,map_mul π₀,map_mul,jetX,jetY,jetZ,jetA,mul_comm Z p]
    simp only [mat,below,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [← neg_mul p Z,← neg_mul p Y]
  · rw [extend_signedEven,map_mul π₀,map_mul,jetX,jetY,jetZ,jetA,mul_comm Z p]
    simp only [mat,belowAdj,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [← neg_mul p X,← neg_mul p Z]

theorem rawT (n : ℕ) :
    (tgt h).d (n+1) n ≫ (E).hom = (E).hom ≫ parity (above p X Y Z) (aboveAdj p X Y Z) n := by
  change (scalar h).map ((Pₜ).complex.d (n+1) n) ≫ (E).hom = _
  have e : (Pₜ).complex.d (n+1) n = dif (π₀ x₀) (π₀ y₀) (π₀ a₀) (π₀ (z₀*a₀)) n :=
    ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q g₀))
      (dif (π₀ x₀) (π₀ y₀) (π₀ a₀) (π₀ (z₀*a₀)))
      (dif_square _ _ _ _ (fact g₀ x₀ y₀ a₀ (z₀*a₀) rfl)) n
  rw [e,dif,parity]
  split
  · rw [extend_signedOdd,map_mul π₀,map_mul,jetX,jetY,jetZ,jetA,mul_comm Z p]
    simp only [mat,above,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [← neg_mul p Y]
  · rw [extend_signedEven,map_mul π₀,map_mul,jetX,jetY,jetZ,jetA,mul_comm Z p]
    simp only [mat,aboveAdj,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [← neg_mul p X]


end OddSeries419
