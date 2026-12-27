import AsymBoundary419
import Mathlib.Algebra.Field.ZMod
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

open AToricHomologyTest419

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "K₂" => ZMod 2
local notation "K₅" => ZMod 5
local notation "P₂" => boundaryJet K₂ 1 0
local notation "P₅" => boundaryJet K₅ 2 2

theorem two_boundary (l : ℕ) :
    (kills ((t K₂ 3)^l) (𝟙 (source K₂ 3 2 1 1 P₂)) ↔ 1≤l) ∧
    (kills ((t K₂ 3)^l) (𝟙 (target K₂ 3 2 1 1 P₂)) ↔ 1≤l) ∧
    (kills ((t K₂ 3)^l) (incl K₂ 3 2 1 1 P₂) ↔ 1≤l) := by
  obtain ⟨s,q,m⟩ := boundary K₂ 1 0 (by decide) (by simp)
  exact ⟨s l,q l,m l⟩

theorem unit_two (R : Type) [CommRing R] : IsUnit ((1:R)-2) := by
  rw [show (1:R)-2= -1 by ring]
  exact isUnit_one.neg

theorem public_boundary (l : ℕ) :
    (kills ((t K₅ 4)^l) (𝟙 (source K₅ 4 2 1 2 P₅)) ↔ 1≤l) ∧
    (kills ((t K₅ 4)^l) (𝟙 (target K₅ 4 2 1 2 P₅)) ↔ 1≤l) ∧
    (kills ((t K₅ 4)^l) (incl K₅ 4 2 1 2 P₅) ↔ 1≤l) := by
  obtain ⟨s,q,m⟩ := boundary K₅ 2 2 (by decide) (unit_two _)
  exact ⟨s l,q l,m l⟩

local notation "σ" => t K₅ 5
theorem strict_jet : σ^3*(σ^3*2)=σ^2*(σ^3*σ^1) := by
  rw [←mul_assoc,←pow_add,t_power_zero K₅ (show 5≤3+3 by decide),zero_mul,
    ←pow_add,←pow_add,t_power_zero K₅ (show 5≤2+(3+1) by decide)]

theorem strict_control (l : ℕ) :
    (kills (σ^l) (𝟙 (source K₅ 5 2 1 3 strict_jet)) ↔ 1≤l) ∧
    (kills (σ^l) (𝟙 (target K₅ 5 2 1 3 strict_jet)) ↔ 1≤l) ∧
    (kills (σ^l) (incl K₅ 5 2 1 3 strict_jet) ↔ 1≤l) := by
  have hw : ordEq ((↑(1:(D K₅ 5)ˣ):D K₅ 5)^(2+3+1)-1*2) (σ^0) := by
    simp only [Units.val_one,one_pow,one_mul,pow_zero]
    exact fun v => iff_of_true ((unit_two _).dvd) (one_dvd _)
  have pr := family K₅ 5 2 1 3 strict_jet (b₁:=3) (b₂:=3) (q:=1) (u:=3) (r:=0)
    (a:=2) (b:=1) 1 2 1 (by simp) rfl (by simp) rfl rfl rfl rfl (by decide)
    (by decide) (by decide) rfl hw (h:=6) rfl
  have im := pr.2.2 (by decide) l
  rw [Nat.zero_add] at im
  exact ⟨(pr.1 l).trans (by omega),(pr.2.1 l).trans (by omega),im.trans (by omega)⟩

end Asym419
