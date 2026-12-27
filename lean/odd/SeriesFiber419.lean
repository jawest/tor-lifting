import SeriesCone419
noncomputable section
namespace OddSeries419
open CategoryTheory CategoryTheory.Limits
open AToricScalar419 OddCentral419 OddThreshold419
open OddBridge419 (mat basis parity basis_eq inc_eq identify source_test arrow_test)
open AToricAdjacentTor419 AToricFixed419 AToricAdjacentChain419 AToricHomologyTest419
set_option maxHeartbeats 350000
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
abbrev scalar := ModuleCat.extendScalars.{0,0,0} (jet h)
abbrev G := (scalar h).mapHomologicalComplex (ComplexShape.down ℕ)
abbrev src := (G h).obj (Pₛ).complex
abbrev tgt := (G h).obj (Pₜ).complex
abbrev liftMap : src h ⟶ tgt h := (G h).map lift₁

abbrev torArrow := ((scalar h).leftDerived 1).map (idealInc x₀ y₀ a₀ a₀ z₀)
abbrev torSource := ((scalar h).leftDerived 1).obj
    (ModuleCat.of (AToricPeriodicExact419.Q g₀) (FI g₀ x₀ (z₀*a₀)))


def V := HomologicalComplex.shortComplexFunctor' (ModuleCat J) (ComplexShape.down ℕ) 2 1 0
abbrev S := (V (k:=k) (N:=N)).obj (src h)
abbrev T := (V (k:=k) (N:=N)).obj (tgt h)
abbrev φ : S h ⟶ T h := (V (k:=k) (N:=N)).map (liftMap h)

def via : (HomologicalComplex.homologyFunctor (ModuleCat J) (ComplexShape.down ℕ) 1) ≅
    (V (k:=k) (N:=N)) ⋙ ShortComplex.homologyFunctor (ModuleCat J) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq'; rfl) (by simp)

theorem on_arrow (a : J) :
    kills a (torArrow h) ↔ kills a (ShortComplex.homologyMap (φ h)) := by
  have e := kills_congr ((Pₛ).isoLeftDerivedObj (scalar h) 1)
    ((Pₜ).isoLeftDerivedObj (scalar h) 1) a (torArrow h)
    ((G h ⋙ HomologicalComplex.homologyFunctor _ _ 1).map lift₁)
    (actual_derived_comm x₀ y₀ a₀ a₀ z₀ (jet h) H₀.1 H₀.2.1 H₀.2.2.1 H₀.2.2.2 1)
  exact e.trans (kills_congr ((via (k:=k) (N:=N)).app (src h)) ((via (k:=k) (N:=N)).app (tgt h)) a _ _
    (via.hom.naturality (liftMap h)))

theorem on_source (a : J) :
    kills a (𝟙 (torSource h)) ↔ kills a (ShortComplex.homologyMap (𝟙 (S h))) := by
  let i : torSource h ≅ (S h).homology :=
    (Pₛ).isoLeftDerivedObj (scalar h) 1 ≪≫ (via (k:=k) (N:=N)).app (src h)
  exact kills_congr i i a _ _ (by simp)

end OddSeries419

