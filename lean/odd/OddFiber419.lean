import OddLengthSeven419
import OddFrame419
import AToricAdjacentTor419
import AToricJetSpecialize419
import AToricHomologyTest419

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


theorem geom : g₀ ≠ 0 ∧ Prime x₀ ∧ ¬ x₀ ∣ z₀ ∧ ¬ x₀ ∣ z₀*z₀ := by
  simpa only [pow_one,pow_two] using
    And.intro (AToricPeriodicExact419.cone_hyp K 1 2).1
      (And.intro (AToricPeriodicExact419.cone_hyp K 1 2).2.1
        (And.intro (AToricPeriodicExact419.cone_hyp K 1 2).2.2
          (AToricPeriodicExact419.cone_hyp K 2 1).2.2))

theorem good : p*(p-χ*yg τ) = 0 := by
  rw [good_residual]
  unfold z
  linear_combination -(τ+τ^2)*t_nil K

theorem bad : p*(p-χ*yb τ) = 0 := by
  rw [bad_residual _ two_zero]
  unfold z
  linear_combination -(1+τ+τ^2+τ^3)*t_nil K

def ev (Y : J) := AToricJetSpecialize419.eval3 K ((mk K).comp Polynomial.C) (p*χ) (p*Y) p

theorem evX (Y : J) : ev Y x₀ = p*χ := AToricJetSpecialize419.eval3_x K _ _ _ _
theorem evY (Y : J) : ev Y y₀ = p*Y := AToricJetSpecialize419.eval3_y K _ _ _ _
theorem evZ (Y : J) : ev Y z₀ = p := AToricJetSpecialize419.eval3_z K _ _ _ _

local notation "H₀" => geom
local notation "Pₛ" => srcRes x₀ y₀ z₀ z₀ z₀ H₀.1 H₀.2.1 H₀.2.2.2
local notation "Pₜ" => tgtRes x₀ y₀ z₀ z₀ z₀ H₀.1 H₀.2.1 H₀.2.2.1
local notation "lift₁" => liftInc x₀ y₀ z₀ z₀ z₀ H₀.1 H₀.2.1 H₀.2.2.1 H₀.2.2.2
variable {Y : J} (h : p*(p-χ*Y)=0)


def jet : AToricPeriodicExact419.Q g₀ →+* J :=
  Ideal.Quotient.lift _ (ev Y) (by
    intro a ha
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    have hz : ev Y g₀ = 0 := by
      unfold AToricPeriodicExact419.rel
      rw [map_sub,map_mul,map_mul,map_mul,evX,evY,evZ]
      linear_combination -p*h
    rw [hz,zero_mul])

theorem jetX : jet h (π₀ x₀) = p*χ := evX _
theorem jetY : jet h (π₀ y₀) = p*Y := evY _
theorem jetZ : jet h (π₀ z₀) = p := evZ _

theorem jet_coordinates :
    jet good (π₀ x₀) = τ^4 ∧ jet bad (π₀ x₀) = τ^4 ∧
    jet good (π₀ y₀) = τ^5+τ^6 ∧ jet bad (π₀ y₀) = τ^5 ∧
    jet good (π₀ z₀) = p ∧ jet bad (π₀ z₀) = p := by
  rw [jetX,jetX,jetY,jetY,jetZ,jetZ]
  obtain ⟨a,b,c⟩ := evaluated_coordinates
  exact ⟨a.symm,a.symm,b.symm,c.symm,rfl,rfl⟩

abbrev scalar := ModuleCat.extendScalars.{0,0,0} (jet h)
abbrev G := (scalar h).mapHomologicalComplex (ComplexShape.down ℕ)
abbrev src := (G h).obj (Pₛ).complex
abbrev tgt := (G h).obj (Pₜ).complex
abbrev liftMap : src h ⟶ tgt h := (G h).map lift₁

abbrev torArrow := ((scalar h).leftDerived 1).map (idealInc x₀ y₀ z₀ z₀ z₀)
abbrev torSource := ((scalar h).leftDerived 1).obj
    (ModuleCat.of (AToricPeriodicExact419.Q g₀) (FI g₀ x₀ (z₀*z₀)))

def V := HomologicalComplex.shortComplexFunctor' (ModuleCat J) (ComplexShape.down ℕ) 2 1 0
abbrev S := V.obj (src h)
abbrev T := V.obj (tgt h)
abbrev φ : S h ⟶ T h := V.map (liftMap h)

def via : (HomologicalComplex.homologyFunctor (ModuleCat J) (ComplexShape.down ℕ) 1) ≅
    V ⋙ ShortComplex.homologyFunctor (ModuleCat J) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq'; rfl) (by simp)

theorem on_arrow (a : J) :
    kills a (torArrow h) ↔ kills a (ShortComplex.homologyMap (φ h)) := by
  have e := kills_congr ((Pₛ).isoLeftDerivedObj (scalar h) 1)
    ((Pₜ).isoLeftDerivedObj (scalar h) 1) a (torArrow h)
    ((G h ⋙ HomologicalComplex.homologyFunctor _ _ 1).map lift₁)
    (actual_derived_comm x₀ y₀ z₀ z₀ z₀ (jet h) H₀.1 H₀.2.1 H₀.2.2.1 H₀.2.2.2 1)
  exact e.trans (kills_congr (via.app (src h)) (via.app (tgt h)) a _ _
    (via.hom.naturality (liftMap h)))

theorem on_source (a : J) :
    kills a (𝟙 (torSource h)) ↔ kills a (ShortComplex.homologyMap (𝟙 (S h))) := by
  let i : torSource h ≅ (S h).homology :=
    (Pₛ).isoLeftDerivedObj (scalar h) 1 ≪≫ via.app (src h)
  exact kills_congr i i a _ _ (by simp)

end OddBridge419

