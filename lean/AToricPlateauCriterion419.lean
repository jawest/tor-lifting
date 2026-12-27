import AToricPlateauRing419

namespace AToricPlateauCriterion419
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

noncomputable def scale (v : J × J) (l : ℕ) : J × J := (τ^l*v.1,τ^l*v.2)
noncomputable def scaledArrow (v : J × J) (l : ℕ) : J × J :=
  (τ^l*(τ^(2*s)*v.1),τ^l*v.2)

def endpointKilled (l : ℕ) : Prop :=
  ∀ v : J × J, A v=0 → ∃ q : J × J, B q=scale k N v l

def arrowKilled (l : ℕ) : Prop :=
  ∀ v : J × J, A v=0 → ∃ q : J × J, B' q=scaledArrow k N s v l

theorem endpoint_exponent (ha : a≤N) (hb : β≤N) (he : D₀=τ^β*(Units.val C)) (l : ℕ) :
    endpointKilled k N a s U V l ↔ a-(N-β)≤l := by
  constructor
  · intro h
    have hc : A (τ^(N-β),-(U*τ^s*τ^(N-β)))=0 := by
      apply (source_normal k N a s β U V C he _).mpr
      constructor
      · rw [←pow_add,Nat.add_sub_of_le hb,t_nil]
      · change τ^a*(-(U*τ^s*τ^(N-β))+U*τ^s*τ^(N-β))=0
        ring
    have hb' := (source_boundaries k N a s β U V C he _).mp (h _ hc)
    have hp := hb'.1
    change τ^a ∣ τ^l*τ^(N-β) at hp
    rw [←pow_add,dvd_pow_iff k N _ _ ha] at hp
    omega
  · intro h v hv
    obtain ⟨hu,hz⟩ := (source_normal k N a s β U V C he v).mp hv
    obtain ⟨u,hu'⟩ := (ann k N β hb v.1).mp hu
    obtain ⟨z,hz'⟩ := (ann k N a ha (v.2+U*τ^s*v.1)).mp hz
    apply (source_boundaries k N a s β U V C he _).mpr
    constructor
    · change τ^a ∣ τ^l*v.1
      rw [hu',←mul_assoc,←pow_add]
      exact dvd_mul_of_dvd_left (pow_dvd_pow τ (by omega)) _
    · change τ^β ∣ τ^l*v.2+U*τ^s*(τ^l*v.1)
      have he' : τ^l*v.2+U*τ^s*(τ^l*v.1)=τ^(l+(N-a))*z := by
        rw [pow_add]
        linear_combination τ^l*hz'
      rw [he']
      exact dvd_mul_of_dvd_left (pow_dvd_pow τ (by omega)) _

private theorem plateauWitness (hD : D₀=0) : D₀=τ^N*(Units.val (1 : Jˣ)) := by
  rw [hD,t_nil,zero_mul]

theorem plateau_arrow (e : ℕ) (hN : N=b+e) (hs : s≤a) (hD : D₀=0) :
    arrowKilled k N a s U V (a-s) ↔ τ^e ∣ Δ := by
  have hp : τ^(a-s)*τ^(2*s)=τ^b := by
    rw [←pow_add]; congr 1; omega
  have hr : τ^(a-s)*τ^s=τ^a := by rw [←pow_add,Nat.sub_add_cancel hs]
  have he := plateauWitness k N a s U V hD
  have hb : b≤N := by omega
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
    change τ^N ∣ τ^(a-s)*(τ^(2*s)*1)+V*τ^s*(τ^(a-s)*(-(U*τ^s))) at ht
    have ht' : τ^(a-s)*(τ^(2*s)*1)+V*τ^s*(τ^(a-s)*(-(U*τ^s)))=-(τ^b*Δ) := by
      have hq : (τ^s)^2=τ^(2*s) := by rw [pow_two,←pow_add]; congr 1; omega
      linear_combination -(U*V-1)*hp-U*V*τ^(a-s)*hq
    rw [ht',t_nil,zero_dvd_iff,neg_eq_zero] at ht
    have hi := (ann k N b hb Δ).mp ht
    rwa [show N-b=e by omega] at hi
  · intro h v hv
    obtain ⟨q,hq⟩ := h
    obtain ⟨z,hz⟩ := (ann k N a ha (v.2+U*τ^s*v.1)).mp
      ((source_normal k N a s N U V 1 he v).mp hv).2
    have hq' : τ^b*Δ=0 := by rw [hq,←mul_assoc,←pow_add,←hN,t_nil,zero_mul]
    have hz' : v.2=-(U*τ^s)*v.1+τ^(N-a)*z := by linear_combination hz
    apply (target_boundaries k N a s N U V 1 he _).mpr
    constructor
    · change τ^N ∣ τ^(a-s)*(τ^(2*s)*v.1)+V*τ^s*(τ^(a-s)*v.2)
      rw [t_nil,zero_dvd_iff,hz']
      have htail : τ^(a-s)*τ^s*τ^(N-a)=0 := by rw [hr,←pow_add,Nat.add_sub_of_le ha,t_nil]
      have hf : (τ^s)^2=τ^(2*s) := by rw [pow_two,←pow_add]; congr 1; omega
      linear_combination -v.1*hq'-v.1*Δ*hp+V*z*htail-U*V*v.1*τ^(a-s)*hf
    · change τ^a ∣ τ^(a-s)*v.2
      refine ⟨-U*v.1+τ^e*z,?_⟩
      have ht : τ^(a-s)*τ^(N-a)=τ^a*τ^e := by
        rw [←pow_add,←pow_add]; congr 1; omega
      rw [hz']
      linear_combination -U*v.1*hr+z*ht

theorem combined_detector (e : ℕ) (hN : N=b+e) (ha₀ : 0<a) (hs : s≤a) (hb : β≤N)
    (he : D₀=τ^β*(Units.val C)) :
    (¬endpointKilled k N a s U V (a-1) ∧ arrowKilled k N a s U V (a-s)) ↔ τ^e ∣ Δ := by
  have ha : a≤N := by omega
  have hp := endpoint_exponent k N a s β U V C ha hb he (a-1)
  constructor
  · rintro ⟨hh,ht⟩
    have hβ : β=N := by
      by_contra hne
      apply hh
      apply hp.mpr
      omega
    have hD : D₀=0 := by rw [he,hβ,t_nil,zero_mul]
    exact (plateau_arrow k N a s U V e hN hs hD).mp ht
  · intro ht
    have hD : D₀=0 := by
      obtain ⟨q,hq⟩ := ht
      have hv : N≤a+2*s+e := by omega
      rw [hq,←mul_assoc,←pow_add,t_power_zero k hv,zero_mul]
    have hβ : β=N := by
      have hc : (τ^β*(Units.val C))=0 := he.symm.trans hD
      have hC : (Units.val C)*Units.val (C⁻¹)=1 := Units.mul_inv C
      have hβ0 : τ^β=0 := by linear_combination Units.val (C⁻¹)*hc-τ^β*hC
      have hdiv : τ^N ∣ τ^β := by rw [hβ0]; exact dvd_zero _
      have hle := (dvd_pow_iff k N N β le_rfl).mp hdiv
      omega
    refine ⟨fun h => ?_, (plateau_arrow k N a s U V e hN hs hD).mpr ht⟩
    have h' := hp.mp h
    omega

#print axioms endpoint_exponent
#print axioms plateau_arrow
#print axioms combined_detector
end AToricPlateauCriterion419
