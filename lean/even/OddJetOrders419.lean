import OddThreshold419
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div

namespace OddJetOrders419
open OddThreshold419 Polynomial
universe u
variable (k : Type u) [Field k] (N : ℕ)
abbrev P := Polynomial k
abbrev I := Ideal.span ({(X : P k)^N} : Set (P k))
abbrev B := P k ⧸ I k N
abbrev mk : P k →+* B k N := Ideal.Quotient.mk _
noncomputable def t : B k N := mk k N X
local notation "τ" => t k N

theorem nil : τ^N=0 := by
  rw [t,←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem zero_iff (n : ℕ) : τ^n=0 ↔ N≤n := by
  constructor
  · intro h
    rw [t,←map_pow] at h
    have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    by_contra hn
    have hc := (Polynomial.X_pow_dvd_iff.mp hd) n (by omega)
    rw [Polynomial.coeff_X_pow,if_pos rfl] at hc
    exact one_ne_zero hc
  · intro h
    rw [←Nat.add_sub_of_le h,pow_add,nil,zero_mul]

theorem pow_dvd_iff (i j : ℕ) (hi : i≤N) : τ^i ∣ τ^j ↔ i≤j := by
  constructor
  · rintro ⟨w,hw⟩
    have hc : τ^(N-i+j)=0 := by
      rw [pow_add,hw,←mul_assoc,←pow_add,Nat.sub_add_cancel hi,nil,zero_mul]
    have h := (zero_iff k N _).mp hc
    omega
  · exact pow_dvd_pow τ

theorem ann_power (i : ℕ) (hi : i≤N) (v : B k N) :
    τ^i*v=0 ↔ ∃ w : B k N, v=τ^(N-i)*w := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective v
    change mk k N a=v at ha
    rw [←ha,t,←map_pow,←map_mul] at h
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hh : (X : P k)^i*a = X^i*(X^(N-i)*c) := by
      rw [hc,←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
    have ha' := mul_left_cancel₀ (pow_ne_zero i (Polynomial.X_ne_zero : (X : P k)≠0)) hh
    refine ⟨mk k N c,?_⟩
    rw [←ha,ha',map_mul,map_pow,t]
  · rintro ⟨w,rfl⟩
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hi,nil,zero_mul]

variable {k N}
local notation "J" => B k N

theorem unit_cancel_zero (a : J) (U : Jˣ) : a*(↑U:J)=0 ↔ a=0 := by
  have hu : (↑U:J)*(↑(U⁻¹):J)=1 := Units.mul_inv U
  constructor
  · intro h
    linear_combination (↑(U⁻¹):J)*h-a*hu
  · intro h
    rw [h,zero_mul]

theorem pow_unit_dvd_iff (i j : ℕ) (hi : i≤N) (U V : Jˣ) :
    (τ^i*(↑U:J)) ∣ τ^j*(↑V:J) ↔ i≤j := by
  rw [←pow_dvd_iff k N i j hi]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨(↑(V⁻¹):J)*(↑U:J)*a,?_⟩
    have hv : (↑V:J)*(↑(V⁻¹):J)=1 := Units.mul_inv V
    linear_combination (↑(V⁻¹):J)*h-τ^j*hv
  · rintro ⟨a,h⟩
    refine ⟨(↑(U⁻¹):J)*(↑V:J)*a,?_⟩
    have hu : (↑U:J)*(↑(U⁻¹):J)=1 := Units.mul_inv U
    linear_combination (↑V:J)*h-τ^i*(↑V:J)*a*hu

/-- The late-stratum central comparison for any visible power-unit orders.
Here the source pivot and both target first-jet bases share the factor p. -/
theorem late_threshold (s a b h l : ℕ) (hs : s≤N) (hm : min a b≤N-s)
    (P U V C : Jˣ) (Z : J)
    (hZ : Z-(τ^a*(↑U:J))*(τ^b*(↑V:J))=τ^h*(↑C:J)) :
    checkedKills (τ^s*(↑P:J)) (τ^a*(↑U:J)) (τ^b*(↑V:J)) Z (τ^l) ↔
      max (N-h) (s-min a b)≤l := by
  have hAnn (v : J) : (τ^s*(↑P:J))*v=0 ↔ ∃ w : J, v=τ^(N-s)*w := by
    rw [show (τ^s*(↑P:J))*v=(τ^s*v)*(↑P:J) by ring,unit_cancel_zero,ann_power k N s hs]
  rw [four_conditions _ _ _ _ _ _ hAnn,hZ]
  have h1 : τ^l*(τ^h*(↑C:J))=τ^(l+h)*(↑C:J) := by rw [pow_add,mul_assoc]
  have h2 : τ^l*(τ^b*(↑V:J))*τ^(N-s)=τ^(l+b+(N-s))*(↑V:J) := by
    rw [pow_add,pow_add]; ring
  have h3 : τ^l*(τ^a*(↑U:J))=τ^(l+a)*(↑U:J) := by rw [pow_add,mul_assoc]
  have h4 : τ^l*τ^(N-s)=τ^(l+(N-s))*(↑(1:Jˣ):J) := by simp [pow_add]
  rw [h1,h2,h3,h4,unit_cancel_zero,unit_cancel_zero,
    zero_iff k N _,zero_iff k N _,
    pow_unit_dvd_iff s _ hs P U,pow_unit_dvd_iff s _ hs P 1]
  by_cases hab : a≤b
  · rw [min_eq_left hab] at hm ⊢
    by_cases hns : s≤N
    · omega
    · contradiction
  · rw [min_eq_right (by omega : b≤a)] at hm ⊢
    omega

#print axioms late_threshold
end OddJetOrders419
