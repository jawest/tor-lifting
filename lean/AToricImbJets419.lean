import AToricSymTests419
import AToricAdjacentTor419

namespace AToricImbJets419
open AToricSymTests419 AToricFixed419 AToricPeriodicExact419 AToricJetSpecialize419
open Polynomial (C)
universe u
variable (k : Type u) [Field k] (p : Bounds)
variable (l : ℕ) (hl : l ≤ p.e)
local notation "X₀" => AToricPeriodicExact419.Xc k
local notation "Y₀" => AToricPeriodicExact419.Yc k
local notation "Z₀" => AToricPeriodicExact419.Zc k
local notation "A₀" => Z₀^p.j
local notation "gg" => AToricPeriodicExact419.rel X₀ Y₀ A₀ (Z₀^p.g*A₀)
local notation "π" => fixedMk gg
local notation "B₀" => AToricSymTests419.J p k
local notation "τ" => t k p.n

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

include hl in
theorem exp_balanced : p.b+l+(p.b-l)=2*p.b := by
  have hs : p.e≤p.s := p.hde
  unfold Bounds.b
  omega

include hl in
theorem rxy (x y w : B₀) : (x*τ^(p.b+l))*(y*τ^(p.b-l))=(τ^p.q*w)^p.m := by
  have hn : p.n≤2*p.b := by
    have he:=p.hde
    unfold Bounds.n Bounds.b Bounds.s
    omega
  calc (x*τ^(p.b+l))*(y*τ^(p.b-l)) = (x*y)*τ^(2*p.b) := by
         rw [← exp_balanced p l hl,pow_add]; ring
    _ = (τ^p.q*w)^p.m := by rw [mul_pow,← pow_mul,q_times_m,t_power_zero k hn,mul_zero,zero_mul]

noncomputable def jet (x y w : B₀) : AToricPeriodicExact419.Q gg →+* B₀ :=
  (coneEval k p.m ((jetMk k p.n).comp C) (x*τ^(p.b+l)) (y*τ^(p.b-l)) (τ^p.q*w)
    (rxy k p l hl x y w)).comp (Ideal.quotEquivOfEq (ideal_agree k p)).toRingHom

theorem jet_mk (x y w : B₀) (u : AToricPeriodicExact419.S k) :
    jet k p l hl x y w (π u) =
      eval3 k ((jetMk k p.n).comp C) (x*τ^(p.b+l)) (y*τ^(p.b-l)) (τ^p.q*w) u := by
  rw [jet,RingHom.comp_apply,fixedMk]
  let ev := coneEval k p.m ((jetMk k p.n).comp C) (x*τ^(p.b+l)) (y*τ^(p.b-l)) (τ^p.q*w)
    (rxy k p l hl x y w)
  exact congrArg ev (Ideal.quotEquivOfEq_mk (ideal_agree k p) u)

theorem jet_x (x y w : B₀) : jet k p l hl x y w (π X₀) = x*τ^(p.b+l) := by
  rw [jet_mk]
  exact eval3_x k _ _ _ _
theorem jet_y (x y w : B₀) : jet k p l hl x y w (π Y₀) = y*τ^(p.b-l) := by
  rw [jet_mk]
  exact eval3_y k _ _ _ _
theorem jet_z (x y w : B₀) : jet k p l hl x y w (π Z₀) = τ^p.q*w := by
  rw [jet_mk]
  exact eval3_z k _ _ _ _
theorem jet_a (x y w : B₀) : jet k p l hl x y w (π A₀) = τ^p.a*w^p.j := by
  rw [map_pow,map_pow,jet_z,mul_pow,← pow_mul]
  rfl
theorem jet_za (x y w : B₀) : jet k p l hl x y w (π (Z₀^p.g*A₀)) = 0 := by
  rw [map_mul,map_mul,map_pow,map_pow,jet_z,jet_a,mul_pow,← pow_mul]
  have hh := h_eq p
  have hb:=shear_bound p
  have h0 : p.n≤p.h+p.a := by unfold Bounds.b at hb; omega
  have hn : τ^p.h*τ^p.a=0 := by rw [← pow_add]; exact t_power_zero k h0
  change (τ^p.h*w^p.g)*(τ^p.a*w^p.j)=0
  linear_combination w^p.g*w^p.j*hn

#print axioms geomHyp
#print axioms rxy
#print axioms jet_a
#print axioms jet_za
end AToricImbJets419
