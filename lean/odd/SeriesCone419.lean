import OddChain419
import OddAnnihilator419

noncomputable section
namespace OddSeries419
open CategoryTheory CategoryTheory.Limits
open AToricScalar419 OddCentral419 OddThreshold419
open AToricAdjacentTor419 AToricFixed419 AToricAdjacentChain419 AToricHomologyTest419
set_option maxHeartbeats 250000
variable {k : Type} [Field k] {N i : ℕ}
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N
local notation "x₀" => AToricPeriodicExact419.Xc k
local notation "y₀" => AToricPeriodicExact419.Yc k
local notation "z₀" => AToricPeriodicExact419.Zc k
local notation "a₀" => z₀^i
local notation "g₀" => AToricPeriodicExact419.rel x₀ y₀ a₀ (z₀*a₀)
local notation "π₀" => fixedMk g₀

theorem geom :
    g₀ ≠ 0 ∧ Prime x₀ ∧ ¬ x₀ ∣ a₀ ∧ ¬ x₀ ∣ z₀*a₀ := by
  rw [←pow_succ']
  exact ⟨(AToricPeriodicExact419.cone_hyp k i (i+1)).1,
    (AToricPeriodicExact419.cone_hyp k i (i+1)).2.1,
    (AToricPeriodicExact419.cone_hyp k i (i+1)).2.2,
    (AToricPeriodicExact419.cone_hyp k (i+1) i).2.2⟩

local notation "H₀" => geom (k:=k) (i:=i)
local notation "Pₛ" => srcRes x₀ y₀ a₀ a₀ z₀ H₀.1 H₀.2.1 H₀.2.2.2
local notation "Pₜ" => tgtRes x₀ y₀ a₀ a₀ z₀ H₀.1 H₀.2.1 H₀.2.2.1
local notation "lift₁" => liftInc x₀ y₀ a₀ a₀ z₀ H₀.1 H₀.2.1 H₀.2.2.1 H₀.2.2.2
variable {Z X Y : AToricJetSpecialize419.D k N}
local notation "p" => Z^i
variable (h : Z^i*(Z-X*Y)=0)

def ev (Z X Y : J) (i : ℕ) := AToricJetSpecialize419.eval3 k
  ((AToricJetSpecialize419.jetMk k N).comp Polynomial.C) (Z^i*X) (Z^i*Y) Z

theorem evX (Z X Y : J) (i : ℕ) : ev (k:=k) (N:=N) Z X Y i x₀ = Z^i*X := AToricJetSpecialize419.eval3_x k _ _ _ _
theorem evY (Z X Y : J) (i : ℕ) : ev (k:=k) (N:=N) Z X Y i y₀ = Z^i*Y := AToricJetSpecialize419.eval3_y k _ _ _ _
theorem evZ (Z X Y : J) (i : ℕ) : ev (k:=k) (N:=N) Z X Y i z₀ = Z := AToricJetSpecialize419.eval3_z k _ _ _ _

def jet (h : p*(Z-X*Y)=0) : AToricPeriodicExact419.Q g₀ →+* J :=
  Ideal.Quotient.lift _ (ev (k:=k) (N:=N) Z X Y i) (by
    intro a ha
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    have hz : ev (k:=k) (N:=N) Z X Y i g₀ = 0 := by
      unfold AToricPeriodicExact419.rel
      rw [map_sub,map_mul,map_mul,map_mul,map_pow,evX,evY,evZ]
      linear_combination -p*h
    rw [hz,zero_mul])

theorem jetX : jet h (π₀ x₀) = p*X := evX (k:=k) (N:=N) Z X Y i
theorem jetY : jet h (π₀ y₀) = p*Y := evY (k:=k) (N:=N) Z X Y i
theorem jetZ : jet h (π₀ z₀) = Z := evZ (k:=k) (N:=N) Z X Y i
theorem jetA : jet h (π₀ a₀) = p := by rw [map_pow,map_pow,jetZ]


end OddSeries419
