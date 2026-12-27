import AToricPlateauRing419
import Mathlib.RingTheory.Nilpotent.Basic

namespace AToricPlateauVal419
open AToricJetSpecialize419
universe u
variable (k : Type u) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => t k N

theorem jetUnit (w : Polynomial k) (hw : w.coeff 0≠0) :
    IsUnit (jetMk k N w) := by
  have h : (Polynomial.X : Polynomial k)^1 ∣ w-Polynomial.C (w.coeff 0) := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    have h0 : i=0 := by omega
    subst i
    simp
  rw [pow_one] at h
  obtain ⟨f,hf⟩ := h
  let c : k →+* J := (jetMk k N).comp Polynomial.C
  obtain ⟨a,ha⟩ := (isUnit_iff_ne_zero.mpr hw).map c
  let q : J := jetMk k N f
  have hj := congrArg (jetMk k N) hf
  simp only [map_sub,map_mul] at hj
  change jetMk k N w-c (w.coeff 0)=τ*q at hj
  let z : J := (↑(a⁻¹) : J)*τ*q
  have hn : IsNilpotent z := by
    refine ⟨N,?_⟩
    change ((↑(a⁻¹) : J)*τ*q)^N=0
    rw [mul_pow,mul_pow,t_nil,mul_zero,zero_mul]
  have hinv : (↑a : J)*(↑(a⁻¹) : J)=1 := Units.mul_inv a
  have he : jetMk k N w=(↑a : J)*(1+z) := by
    change jetMk k N w=(↑a : J)*(1+(↑(a⁻¹) : J)*τ*q)
    rw [← ha] at hj
    linear_combination hj-τ*q*hinv
  rw [he]
  exact a.isUnit.mul hn.isUnit_one_add

theorem power_normal_form (v : J) : ∃ β≤N, ∃ C : Jˣ, v=τ^β*(Units.val C) := by
  classical
  by_cases hv : v=0
  · exact ⟨N,le_rfl,1,by rw [hv,t_nil,zero_mul]⟩
  have hc : ∃ n : ℕ, ∃ hn : n<N, coeff k N v ⟨n,hn⟩≠0 := by
    by_contra H
    apply hv
    apply coeff_injective k N
    funext i
    rw [coeff_zero]
    by_contra hi
    exact H ⟨i.val,i.isLt,hi⟩
  let β := Nat.find hc
  obtain ⟨hβ,hβc⟩ := Nat.find_spec hc
  let f := rep k N v
  have hfv : jetMk k N f=v := rep_spec k N v
  have hd : (Polynomial.X : Polynomial k)^β ∣ f := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro n hn
    let i : Fin N := ⟨n,hn.trans hβ⟩
    have he : f.coeff n=coeff k N v i := by rw [← hfv,coeff_mk]
    rw [he]
    by_contra h0
    exact (Nat.find_min hc hn) ⟨i.isLt,h0⟩
  obtain ⟨g,hg⟩ := hd
  have hvg : v=τ^β*jetMk k N g := by
    rw [←hfv,hg,map_mul,map_pow,t]
  have hgc : g.coeff 0≠0 := by
    intro h0
    apply hβc
    let i : Fin N := ⟨β,hβ⟩
    have he := congrArg (fun q : J => coeff k N q i) hvg
    change coeff k N v i=coeff k N (τ^β*jetMk k N g) i at he
    rw [coeff_shift,if_pos le_rfl,coeff_mk] at he
    simpa only [i,Fin.val_mk,Nat.sub_self,h0] using he
  obtain ⟨C,hC⟩ := jetUnit k N g hgc
  exact ⟨β,hβ.le,C,hvg.trans (congrArg (τ^β*·) hC.symm)⟩

#print axioms jetUnit
#print axioms power_normal_form
end AToricPlateauVal419
