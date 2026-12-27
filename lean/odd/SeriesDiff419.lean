import SeriesRaw419
import SeriesTest419

noncomputable section
namespace OddSeries419
open CategoryTheory CategoryTheory.Limits
open AToricScalar419 OddCentral419 OddThreshold419
open OddBridge419 (mat basis parity basis_eq inc_eq identify source_test arrow_test)
open AToricAdjacentTor419 AToricFixed419 AToricAdjacentChain419 AToricHomologyTest419
set_option maxHeartbeats 430000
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

theorem wireS (n : ℕ) :
    (src h).d (n+1) n ≫ (srcFrame h n).hom =
    (srcFrame h (n+1)).hom ≫ parity (diag 0 p) (diag p 0) n := by
  change _ ≫ ((E).hom ≫ (basis (below_plateau p X Y Z h) n).hom) =
    ((E).hom ≫ (basis (below_plateau p X Y Z h) (n+1)).hom) ≫ _
  rw [←Category.assoc,rawS,Category.assoc,basis_eq,Category.assoc]

theorem wireT (n : ℕ) :
    (tgt h).d (n+1) n ≫ (tgtFrame h n).hom =
    (tgtFrame h (n+1)).hom ≫ parity (diag (-p) 0) (diag 0 (-p)) n := by
  change _ ≫ ((E).hom ≫ (basis (above_plateau p X Y Z h) n).hom) =
    ((E).hom ≫ (basis (above_plateau p X Y Z h) (n+1)).hom) ≫ _
  rw [←Category.assoc,rawT,Category.assoc,basis_eq,Category.assoc]

theorem wireW :
    (φ h).τ₂ ≫ (tgtFrame h 1).hom =
    (srcFrame h 1).hom ≫ mat !![Z-X*Y,Y;-X,1] := by
  have e := actual_derived_entries x₀ y₀ a₀ a₀ z₀ (jet h) H₀.1 H₀.2.1 H₀.2.2.1 H₀.2.2.2 1
  rw [jetZ] at e
  change (scalar h).map ((lift₁).f 1) ≫ (E).hom = (E).hom ≫ mat (diag Z 1) at e
  change (scalar h).map ((lift₁).f 1) ≫ ((E).hom ≫ mat (upper Y)) =
    ((E).hom ≫ mat (lower X)) ≫ _
  rw [←Category.assoc,e,Category.assoc,inc_eq,Category.assoc]

theorem arrow_formula (a : J) : kills a (torArrow h) ↔ checkedKills p X Y Z a := by
  rw [on_arrow]
  exact (kills_coordinates (φ h) a (srcFrame h 1) (srcFrame h 0)
    (tgtFrame h 2) (tgtFrame h 1) (mat (diag 0 p)) (mat (diag 0 (-p)))
    (mat !![Z-X*Y,Y;-X,1]) (wireS h 0) (wireT h 1) (wireW h)).trans (central_test p X Y Z a)

theorem source_formula (a : J) : kills a (𝟙 (torSource h)) ↔ p ∣ a := by
  rw [on_source]
  have hw : (𝟙 (S h) : S h ⟶ S h).τ₂ ≫ (srcFrame h 1).hom =
      (srcFrame h 1).hom ≫ 𝟙 (F J) := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp,Category.comp_id]
  exact (kills_coordinates (𝟙 (S h)) a (srcFrame h 1) (srcFrame h 0)
    (srcFrame h 2) (srcFrame h 1) (mat (diag 0 p)) (mat (diag p 0))
    (𝟙 (F J)) (wireS h 0) (wireS h 1) hw).trans (source_test p a)

variable {Y' : AToricJetSpecialize419.D k N} (h' : Z^i*(Z-X*Y')=0)

def sameSource : src h ≅ src h' :=
  identify _ _ (srcFrame h) (srcFrame h') _ (wireS h) (wireS h')

def sameTarget : tgt h ≅ tgt h' :=
  identify _ _ (tgtFrame h) (tgtFrame h') _ (wireT h) (wireT h')

end OddSeries419
