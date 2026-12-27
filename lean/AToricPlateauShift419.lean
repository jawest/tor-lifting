import AToricPlateauCriterion419

namespace AToricPlateauShift419
open AToricPlateauCriterion419
open AToricJetSpecialize419 AToricPlateauRing419
universe u
variable (k : Type u) [Field k] (N a s β : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => t k N
variable (U V : AToricJetSpecialize419.D k N) (C : (AToricJetSpecialize419.D k N)ˣ)
local notation "b" => a+s
local notation "D₀" => τ^(a+2*s)*(U*V-1)
local notation "Δ" => U*V-1
local notation "A" => source k N a s U V
local notation "B" => sourceBoundary k N a s U V
local notation "B'" => targetBoundary k N a s U V

theorem shift_on_plateau (e i : ℕ) (hN : N=b+e) (hs : s≤a) (hD : D₀=0) :
    arrowKilled k N a s U V (a-s+i) ↔ τ^(b+i)*Δ=0 := by
  let l := a-s+i
  change arrowKilled k N a s U V l ↔ _
  have hp : τ^l*τ^(2*s)=τ^(b+i) := by
    rw [←pow_add]; congr 1; dsimp [l]; omega
  have hr : τ^l*τ^s=τ^a*τ^i := by
    rw [←pow_add,←pow_add]; congr 1; dsimp [l]; omega
  have he : D₀=τ^N*(Units.val (1 : Jˣ)) := by rw [hD,t_nil,zero_mul]
  have ha : a≤N := by omega
  constructor
  · intro h
    have hc : A ((1:J),-(U*τ^s))=0 := by
      apply (source_normal k N a s N U V 1 he _).mpr
      constructor
      · change τ^N*(1:J)=0
        rw [t_nil,zero_mul]
      · change τ^a*(-(U*τ^s)+U*τ^s*1)=0
        ring
    have ht := ((target_boundaries k N a s N U V 1 he _).mp (h _ hc)).1
    change τ^N ∣ τ^l*(τ^(2*s)*1)+V*τ^s*(τ^l*(-(U*τ^s))) at ht
    have ht' : τ^l*(τ^(2*s)*1)+V*τ^s*(τ^l*(-(U*τ^s)))=-(τ^(b+i)*Δ) := by
      have hq : (τ^s)^2=τ^(2*s) := by rw [pow_two,←pow_add]; congr 1; omega
      linear_combination -(U*V-1)*hp-U*V*τ^l*hq
    rwa [ht',t_nil,zero_dvd_iff,neg_eq_zero] at ht
  · intro h v hv
    obtain ⟨z,hz⟩ := (ann k N a ha (v.2+U*τ^s*v.1)).mp
      ((source_normal k N a s N U V 1 he v).mp hv).2
    have hz' : v.2=-(U*τ^s)*v.1+τ^(N-a)*z := by linear_combination hz
    apply (target_boundaries k N a s N U V 1 he _).mpr
    constructor
    · change τ^N ∣ τ^l*(τ^(2*s)*v.1)+V*τ^s*(τ^l*v.2)
      rw [t_nil,zero_dvd_iff,hz']
      have htail : τ^l*τ^s*τ^(N-a)=0 := by
        rw [←pow_add,←pow_add,t_power_zero k (by dsimp [l]; omega)]
      have hf : (τ^s)^2=τ^(2*s) := by rw [pow_two,←pow_add]; congr 1; omega
      linear_combination -v.1*h-v.1*Δ*hp+V*z*htail-U*V*v.1*τ^l*hf
    · change τ^a ∣ τ^l*v.2
      refine ⟨-τ^i*U*v.1+τ^(e+i)*z,?_⟩
      have ht : τ^l*τ^(N-a)=τ^a*τ^(e+i) := by
        rw [←pow_add,←pow_add]; congr 1; dsimp [l]; omega
      rw [hz']
      linear_combination -U*v.1*hr+z*ht

#print axioms shift_on_plateau
end AToricPlateauShift419
