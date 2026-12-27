import AToricJetSpecialize419
import Mathlib.Tactic.LinearCombination

namespace AToricPlateauRing419
open AToricJetSpecialize419
universe u
variable (k : Type u) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => t k N

theorem ann (i : ℕ) (hi : i≤N) (v : J) :
    τ^i*v=0 ↔ τ^(N-i) ∣ v := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective v
    change jetMk k N a=v at ha
    rw [←ha,t,←map_pow,←map_mul] at h
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have e : (Polynomial.X : Polynomial k)^i*a = Polynomial.X^i*(Polynomial.X^(N-i)*q) := by
      rw [hq,←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
    have ea := mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial k)≠0)) e
    refine ⟨jetMk k N q,?_⟩
    rw [←ha,ea,map_mul,map_pow]
    rfl
  · rintro ⟨q,rfl⟩
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hi,t_nil,zero_mul]

theorem dvd_pow_iff (a b : ℕ) (ha : a≤N) : τ^a ∣ τ^b ↔ a≤b := by
  constructor
  · rintro ⟨q,hq⟩
    by_contra h
    let i : Fin N := ⟨b,(Nat.lt_of_not_ge h).trans_le ha⟩
    have e := congrArg (fun v : J => coeff k N v i) hq
    change coeff k N (τ^b) i=coeff k N (τ^a*q) i at e
    rw [coeff_tpow,if_pos rfl,coeff_shift,if_neg h] at e
    exact one_ne_zero e
  · exact pow_dvd_pow _

variable (a s β : ℕ)
variable (U V : AToricJetSpecialize419.D k N) (C : (AToricJetSpecialize419.D k N)ˣ)
local notation "b" => a+s
local notation "h" => a+2*s
local notation "D₀" => τ^h*(U*V-1)
local notation "c" => Units.val C
local notation "ci" => Units.val (C⁻¹)

noncomputable def source (v : J × J) : J × J :=
  (-τ^h*v.1 - V*τ^b*v.2,U*τ^b*v.1+τ^a*v.2)
noncomputable def sourceBoundary (v : J × J) : J × J :=
  (τ^a*v.1+V*τ^b*v.2,-U*τ^b*v.1-τ^h*v.2)
noncomputable def targetBoundary (v : J × J) : J × J :=
  (τ^h*v.1+V*τ^b*v.2,-U*τ^b*v.1-τ^a*v.2)

theorem source_normal (he : D₀=τ^β*c) (v : J × J) :
    source k N a s U V v=0 ↔ τ^β*v.1=0 ∧ τ^a*(v.2+U*τ^s*v.1)=0 := by
  have hP : τ^a*τ^s=τ^b := (pow_add ..).symm
  have hQ : τ^b*τ^s=τ^h := by rw [←pow_add]; congr 1; omega
  have hi : c*ci=1 := Units.mul_inv C
  constructor
  · intro hv
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    change -τ^h*v.1 - V*τ^b*v.2=0 at h1
    change U*τ^b*v.1+τ^a*v.2=0 at h2
    have h2' : τ^a*(v.2+U*τ^s*v.1)=0 := by linear_combination h2+U*v.1*hP
    have hD : D₀*v.1=0 := by
      linear_combination h1+V*τ^s*h2-U*V*v.1*hQ-V*v.2*hP
    rw [he] at hD
    refine ⟨?_,h2'⟩
    linear_combination ci*hD-τ^β*v.1*hi
  · rintro ⟨h1,h2⟩
    have hD : D₀*v.1=0 := by rw [he,mul_comm (τ^β) c,mul_assoc,h1,mul_zero]
    apply Prod.ext
    · change -τ^h*v.1-V*τ^b*v.2=0
      linear_combination hD-V*τ^s*h2+U*V*v.1*hQ+U*V*v.1*τ^s*hP+V*v.2*hP
    · change U*τ^b*v.1+τ^a*v.2=0
      linear_combination h2-U*v.1*hP

theorem source_boundaries (he : D₀=τ^β*c) (v : J × J) :
    (∃ q, sourceBoundary k N a s U V q=v) ↔
      (τ^a ∣ v.1) ∧ (τ^β ∣ v.2+U*τ^s*v.1) := by
  have hP : τ^a*τ^s=τ^b := (pow_add ..).symm
  have hQ : τ^b*τ^s=τ^h := by rw [←pow_add]; congr 1; omega
  have hi : c*ci=1 := Units.mul_inv C
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨⟨q.1+V*τ^s*q.2,?_⟩,⟨c*q.2,?_⟩⟩
    · change τ^a*q.1+V*τ^b*q.2=τ^a*(q.1+V*τ^s*q.2)
      linear_combination -V*q.2*hP
    · change -U*τ^b*q.1-τ^h*q.2+U*τ^s*(τ^a*q.1+V*τ^b*q.2)=τ^β*(c*q.2)
      linear_combination q.2*he+U*q.1*hP-U*V*q.2*hQ
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨(x-V*τ^s*ci*y,ci*y),Prod.ext ?_ ?_⟩
    · change τ^a*(x-V*τ^s*ci*y)+V*τ^b*(ci*y)=v.1
      linear_combination -hx-V*ci*y*hP
    · change -U*τ^b*(x-V*τ^s*ci*y)-τ^h*(ci*y)=v.2
      linear_combination -hy+U*τ^s*hx+ci*y*he+τ^β*y*hi+U*x*hP+U*V*ci*y*hQ

theorem target_boundaries (he : D₀=τ^β*c) (v : J × J) :
    (∃ q, targetBoundary k N a s U V q=v) ↔
      (τ^β ∣ v.1+V*τ^s*v.2) ∧ (τ^a ∣ v.2) := by
  have hP : τ^a*τ^s=τ^b := (pow_add ..).symm
  have hQ : τ^b*τ^s=τ^h := by rw [←pow_add]; congr 1; omega
  have hi : c*ci=1 := Units.mul_inv C
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨⟨-c*q.1,?_⟩,⟨-q.2-U*τ^s*q.1,?_⟩⟩
    · change τ^h*q.1+V*τ^b*q.2+V*τ^s*(-U*τ^b*q.1-τ^a*q.2)=τ^β*(-c*q.1)
      linear_combination -q.1*he-V*q.2*hP-U*V*q.1*hQ
    · change -U*τ^b*q.1-τ^a*q.2=τ^a*(-q.2-U*τ^s*q.1)
      linear_combination U*q.1*hP
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨(-ci*x,-y+U*τ^s*ci*x),Prod.ext ?_ ?_⟩
    · change τ^h*(-ci*x)+V*τ^b*(-y+U*τ^s*ci*x)=v.1
      linear_combination -hx+V*τ^s*hy+ci*x*he+τ^β*x*hi+V*y*hP+U*V*ci*x*hQ
    · change -U*τ^b*(-ci*x)-τ^a*(-y+U*τ^s*ci*x)=v.2
      linear_combination -hy-U*ci*x*hP

#print axioms ann
#print axioms dvd_pow_iff
#print axioms source_normal
#print axioms source_boundaries
#print axioms target_boundaries
end AToricPlateauRing419
