import AToricJetSpecialize419
import Mathlib.Tactic.LinearCombination

namespace AToricSymTests419
open AToricJetSpecialize419
open Polynomial (X X_ne_zero)
universe u

structure Bounds where
  j : ℕ
  g : ℕ
  d : ℕ
  e : ℕ
  hj : 0<j
  hd : 0<d
  he : 0<e
  hg : 0<g
  hgj : g≤2*j
  hde : e≤d*g

def Bounds.m (p : Bounds) := 2*p.j+p.g
def Bounds.q (p : Bounds) := 2*p.d
def Bounds.s (p : Bounds) := p.d*p.g
def Bounds.h (p : Bounds) := p.q*p.g
def Bounds.a (p : Bounds) := p.q*p.j
def Bounds.b (p : Bounds) := p.a+p.s
def Bounds.n (p : Bounds) := p.b+p.e
def Bounds.r (p : Bounds) := p.a-p.s

variable (p : Bounds)
theorem a_bound : p.s≤p.a := by
  unfold Bounds.a Bounds.q Bounds.s
  have h := Nat.mul_le_mul_left p.d p.hgj
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
theorem h_eq : p.h=2*p.s := by simp [Bounds.h, Bounds.s, Bounds.q, Nat.mul_assoc]
theorem b_lt : p.b<p.n := Nat.lt_add_of_pos_right p.he
theorem q_lt : p.q<p.n := by
  have h : p.q≤p.a := by
    unfold Bounds.a
    simpa using Nat.mul_le_mul_left p.q p.hj
  have e:=p.he
  have d:=p.hd
  unfold Bounds.n Bounds.b
  omega
theorem shear_bound : p.n≤p.b+p.s := by
  unfold Bounds.n
  have h:=p.hde
  change p.e≤p.s at h
  omega
theorem r_plus_q : p.r+p.h=p.b := by
  have h:=a_bound p
  have e := h_eq p
  unfold Bounds.r Bounds.b
  omega
theorem r_plus_d : p.r+p.s=p.a := by
  have h:=a_bound p
  unfold Bounds.r
  omega
theorem cancel_n : p.r+(p.n-p.a)=p.a+(p.n-p.b) := by
  have h:=a_bound p
  have e:=p.he
  unfold Bounds.r Bounds.n Bounds.b
  omega
theorem q_times_m : p.q*p.m=2*p.b := by
  unfold Bounds.q Bounds.m Bounds.b Bounds.a Bounds.s Bounds.q
  ring

variable (k : Type u) [Field k]
abbrev J := D k p.n
local notation "τ" => t k p.n

theorem power_zero (m : ℕ) (hm : p.n≤m) : τ^m = 0 :=
  t_power_zero k hm

theorem nonboundary_zero (b : J p k) :
    (τ^p.b,(0 : J p k)) ≠ (0,-τ^p.a*b) := by
  intro h
  have e := congrArg (fun r : J p k × J p k => coeff k p.n r.1 ⟨p.b,b_lt p⟩) h
  change coeff k p.n (τ^p.b) _ = coeff k p.n 0 _ at e
  rw [coeff_tpow,AToricJetSpecialize419.coeff_zero] at e
  exact one_ne_zero (by simpa only [if_true] using e)

private theorem ann (l : ℕ) (hl : l≤p.n) (v : J p k) (h : τ^l*v=0) :
    ∃ w : J p k, v=τ^(p.n-l)*w := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective v
  change jetMk k p.n a = v at ha
  rw [← ha,t,← map_pow,← map_mul] at h
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have e : (X : Polynomial k)^l*a = X^l*(X^(p.n-l)*w) := by
    rw [hw,← mul_assoc,← pow_add,Nat.add_sub_of_le hl]
  have e' := mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero : (X : Polynomial k) ≠ 0)) e
  refine ⟨jetMk k p.n w,?_⟩
  conv_lhs => rw [← ha,e',map_mul,map_pow]
  rfl

theorem unit_image (u v : J p k) (h : τ^p.b*u+τ^p.a*v=0) :
    ∃ b : J p k, (τ^p.r*(τ^p.h*u),τ^p.r*v)=(τ^p.b*b,-τ^p.a*b) := by
  have hp : τ^p.b=τ^p.a*τ^p.s := pow_add _ _ _
  have hh : τ^p.a*(v+τ^p.s*u)=0 := by
    rw [hp] at h
    linear_combination h
  have ha : p.a≤p.n := by
    unfold Bounds.n Bounds.b
    omega
  obtain ⟨w,hw⟩ := ann p k p.a ha _ hh
  have ve : v=-τ^p.s*u+τ^(p.n-p.a)*w := by linear_combination hw
  refine ⟨u-τ^(p.n-p.b)*w,Prod.ext ?_ ?_⟩
  · change τ^p.r*(τ^p.h*u)=τ^p.b*(u-τ^(p.n-p.b)*w)
    rw [← mul_assoc,← pow_add,r_plus_q,mul_sub,← mul_assoc,← pow_add,
      Nat.add_sub_of_le (Nat.le_of_lt (b_lt p)),t_nil,zero_mul,sub_zero]
  · change τ^p.r*v=-τ^p.a*(u-τ^(p.n-p.b)*w)
    calc
      τ^p.r*v = τ^p.r*(-τ^p.s*u+τ^(p.n-p.a)*w) := by rw [ve]
      _ = -(τ^(p.r+p.s)*u)+τ^(p.r+(p.n-p.a))*w := by
        rw [pow_add,pow_add]
        ring
      _ = -τ^p.a*(u-τ^(p.n-p.b)*w) := by
        rw [r_plus_d,cancel_n,pow_add]
        ring

#print axioms r_plus_q
#print axioms q_times_m
#print axioms nonboundary_zero
#print axioms unit_image
end AToricSymTests419
