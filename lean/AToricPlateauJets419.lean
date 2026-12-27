import AToricSymTests419
import AToricAdjacentTor419

namespace AToricPlateauJets419
open AToricSymTests419 AToricFixed419 AToricPeriodicExact419 AToricJetSpecialize419
open Polynomial (C)
universe u
variable (k : Type u) [Field k] (p : Bounds) (e : ℕ) (he : e≤p.b)
local notation "X₀" => AToricPeriodicExact419.Xc k
local notation "Y₀" => AToricPeriodicExact419.Yc k
local notation "Z₀" => AToricPeriodicExact419.Zc k
local notation "A₀" => Z₀^p.j
local notation "gg" => AToricPeriodicExact419.rel X₀ Y₀ A₀ (Z₀^p.g*A₀)
local notation "π" => fixedMk gg
local notation "B₀" => AToricJetSpecialize419.D k (p.b+e)
local notation "τ" => t k (p.b+e)

theorem ideal_agree :
    Ideal.span ({gg} : Set (AToricPeriodicExact419.S k)) =
      Ideal.span {AToricJetSpecialize419.rel k p.m} := by
  have h : A₀*(Z₀^p.g*A₀)=Z₀^p.m := by
    unfold Bounds.m
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have e : gg=AToricJetSpecialize419.rel k p.m := by
    unfold AToricPeriodicExact419.rel AToricJetSpecialize419.rel
    rw [h]
    rfl
  rw [e]

theorem geomHyp : gg ≠ 0 ∧ Prime X₀ ∧ ¬ X₀ ∣ A₀ ∧ ¬ X₀ ∣ Z₀^p.g*A₀ := by
  have h := cone_hyp k p.j (p.j+p.g)
  refine ⟨?_,h.2.1,h.2.2,?_⟩
  · rw [← pow_add, Nat.add_comm p.g p.j]
    exact h.1
  · rw [← pow_add, Nat.add_comm p.g p.j]
    exact (cone_hyp k (p.j+p.g) p.j).2.2

include he in
theorem rxy (x y : B₀) : (x*τ^p.b)*(y*τ^p.b)=(τ^p.q)^p.m := by
  have hn : p.b+e≤2*p.b := by omega
  calc (x*τ^p.b)*(y*τ^p.b) = (x*y)*τ^(2*p.b) := by rw [show 2*p.b=p.b+p.b by omega, pow_add τ p.b p.b]; ring
    _ = (τ^p.q)^p.m := by rw [← pow_mul,q_times_m,t_power_zero k hn,mul_zero]

noncomputable def jet (x y : B₀) : AToricPeriodicExact419.Q gg →+* B₀ :=
  (coneEval k p.m ((jetMk k (p.b+e)).comp C) (x*τ^p.b) (y*τ^p.b) (τ^p.q)
    (rxy k p e he x y)).comp (Ideal.quotEquivOfEq (ideal_agree k p)).toRingHom

theorem jet_mk (x y : B₀) (u : AToricPeriodicExact419.S k) :
    jet k p e he x y (π u) =
      eval3 k ((jetMk k (p.b+e)).comp C) (x*τ^p.b) (y*τ^p.b) (τ^p.q) u := by
  rw [jet,RingHom.comp_apply,fixedMk]
  let ev := coneEval k p.m ((jetMk k (p.b+e)).comp C) (x*τ^p.b) (y*τ^p.b) (τ^p.q)
    (rxy k p e he x y)
  exact congrArg ev (Ideal.quotEquivOfEq_mk (ideal_agree k p) u)

theorem jet_x (x y : B₀) : jet k p e he x y (π X₀) = x*τ^p.b := by
  rw [jet_mk]
  exact eval3_x k _ _ _ _
theorem jet_y (x y : B₀) : jet k p e he x y (π Y₀) = y*τ^p.b := by
  rw [jet_mk]
  exact eval3_y k _ _ _ _
theorem jet_z (x y : B₀) : jet k p e he x y (π Z₀) = τ^p.q := by
  rw [jet_mk]
  exact eval3_z k _ _ _ _
theorem jet_a (x y : B₀) : jet k p e he x y (π A₀) = τ^p.a := by
  rw [map_pow,map_pow,jet_z,← pow_mul]
  rfl
theorem jet_za (x y : B₀) : jet k p e he x y (π (Z₀^p.g*A₀)) = τ^(p.a+2*p.s) := by
  rw [map_mul,map_mul,map_pow,map_pow,jet_z,jet_a,←pow_mul,←pow_add]
  have hh:=h_eq p
  change τ^(p.h+p.a)=τ^(p.a+2*p.s)
  rw [hh,Nat.add_comm (2*p.s) p.a]

#print axioms geomHyp
#print axioms rxy
#print axioms jet_a
#print axioms jet_za
end AToricPlateauJets419
