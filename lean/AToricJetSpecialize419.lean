import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace AToricJetSpecialize419
open Polynomial

variable (k : Type*) [Field k]
abbrev D (n : ℕ) := Polynomial k ⧸ Ideal.span {(X : Polynomial k)^n}
noncomputable def jetMk (n : ℕ) : Polynomial k →+* D k n :=
  Ideal.Quotient.mk _
noncomputable def t (n : ℕ) : D k n := jetMk k n X

theorem t_nil (n : ℕ) : t k n ^ n = 0 := by
  rw [t, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem t_power_zero {n d : ℕ} (h : n ≤ d) : t k n ^ d = 0 := by
  rw [← Nat.add_sub_of_le h, pow_add, t_nil, zero_mul]

noncomputable def rep (n : ℕ) (u : D k n) : Polynomial k :=
  Classical.choose (Ideal.Quotient.mk_surjective u)
theorem rep_spec (n : ℕ) (u : D k n) : jetMk k n (rep k n u) = u :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective u)
noncomputable def coeff (n : ℕ) (u : D k n) (i : Fin n) : k :=
  (rep k n u).coeff i

@[simp] theorem coeff_mk (n : ℕ) (p : Polynomial k) (i : Fin n) :
    coeff k n (jetMk k n p) i = p.coeff i := by
  have h := rep_spec k n (jetMk k n p)
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ p at h
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have e := X_pow_dvd_iff.mp hd i i.isLt
  simpa [coeff, sub_eq_zero] using e

theorem coeff_injective (n : ℕ) : Function.Injective (coeff k n) := by
  intro u v h
  rw [← rep_spec k n u,← rep_spec k n v]
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  apply X_pow_dvd_iff.mpr
  intro i hi
  have e := congrFun h ⟨i,hi⟩
  simpa [coeff, sub_eq_zero] using e

@[simp] theorem coeff_zero (n : ℕ) (i : Fin n) : coeff k n 0 i = 0 := by
  rw [← (jetMk k n).map_zero,coeff_mk, Polynomial.coeff_zero]
@[simp] theorem coeff_add (n : ℕ) (u v : D k n) (i : Fin n) :
    coeff k n (u+v) i = coeff k n u i + coeff k n v i := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective v
  change coeff k n (jetMk k n p+jetMk k n q) i =
    coeff k n (jetMk k n p) i + coeff k n (jetMk k n q) i
  rw [← (jetMk k n).map_add,coeff_mk,coeff_mk,coeff_mk,Polynomial.coeff_add]
@[simp] theorem coeff_neg (n : ℕ) (u : D k n) (i : Fin n) :
    coeff k n (-u) i = -coeff k n u i := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective u
  change coeff k n (-jetMk k n p) i = -coeff k n (jetMk k n p) i
  rw [← (jetMk k n).map_neg,coeff_mk,coeff_mk,Polynomial.coeff_neg]
theorem coeff_shift (n d : ℕ) (u : D k n) (i : Fin n) :
    coeff k n (t k n ^ d * u) i =
      if d ≤ i.val then coeff k n u ⟨i.val-d, lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩ else 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective u
  change coeff k n (t k n ^ d * jetMk k n p) i = _
  rw [t, ← map_pow, ← map_mul,coeff_mk,coeff_X_pow_mul']
  have hh : ∀ j : Fin n, coeff k n (Ideal.Quotient.mk (Ideal.span {X^n}) p) j = p.coeff j :=
    coeff_mk k n p
  by_cases h : d ≤ i.val <;> simp only [h,if_true,if_false,hh]

@[simp] theorem coeff_tpow (n d : ℕ) (i : Fin n) :
    coeff k n (t k n ^ d) i = if d = i.val then 1 else 0 := by
  rw [t, ← map_pow, coeff_mk, coeff_X_pow]
  by_cases h : d = i.val <;> simp [h,eq_comm]

-- Cone with the same iterated-polynomial coordinates as the periodic resolution.
abbrev S := Polynomial (Polynomial (Polynomial k))
noncomputable def Xc : S k := X
noncomputable def Yc : S k := C X
noncomputable def Zc : S k := C (C X)
noncomputable def rel (m : ℕ) : S k := Xc k * Yc k - Zc k ^ m
abbrev Q {R : Type*} [CommRing R] (f : R) := R ⧸ Ideal.span {f}
abbrev Cone (m : ℕ) := Q (rel k m)
noncomputable def coneMk (m : ℕ) : S k →+* Cone k m := Ideal.Quotient.mk _

noncomputable def eval3 {B : Type*} [CommRing B] (f : k →+* B)
    (x y z : B) : S k →+* B :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom f z) y) x
@[simp] theorem eval3_x {B : Type*} [CommRing B] (f : k →+* B) (x y z : B) :
    eval3 k f x y z (Xc k) = x := by simp [eval3,Xc,eval₂RingHom]
@[simp] theorem eval3_y {B : Type*} [CommRing B] (f : k →+* B) (x y z : B) :
    eval3 k f x y z (Yc k) = y := by simp [eval3,Yc,eval₂RingHom]
@[simp] theorem eval3_z {B : Type*} [CommRing B] (f : k →+* B) (x y z : B) :
    eval3 k f x y z (Zc k) = z := by simp [eval3,Zc,eval₂RingHom]

noncomputable def coneEval (m : ℕ) {B : Type*} [CommRing B] (f : k →+* B)
    (x y z : B) (h : x*y=z^m) : Cone k m →+* B :=
  Ideal.Quotient.lift _ (eval3 k f x y z) (by
    intro p hp
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hp
    have er : (eval3 k f x y z) (rel k m) = 0 := by
      have ee := (eval3 k f x y z).map_add (rel k m) (Zc k ^ m)
      have e : rel k m + Zc k ^ m = Xc k * Yc k := by unfold rel; ring
      rw [e,(eval3 k f x y z).map_mul,(eval3 k f x y z).map_pow,
        eval3_x,eval3_y,eval3_z,h] at ee
      exact add_right_cancel (ee.symm.trans (zero_add (z^m)).symm)
    rw [(eval3 k f x y z).map_mul,er,zero_mul])
@[simp] theorem coneEval_mk (m : ℕ) {B : Type*} [CommRing B] (f : k →+* B)
    (x y z : B) (h : x*y=z^m) (p : S k) :
    coneEval k m f x y z h (coneMk k m p) = eval3 k f x y z p := rfl

section Signed
local notation "τ" => t k 5
local notation "J" => D k 5

private theorem rxy (c : J) : (c*τ^4)*(c*τ^4) = (τ^3)^3 := by
  calc (c*τ^4)*(c*τ^4) = c^2*τ^8 := by ring
    _ = (τ^3)^3 := by rw [← pow_mul,t_power_zero k (by decide : 5 ≤ 8),
      t_power_zero k (by decide : 5 ≤ 3*3),mul_zero]

noncomputable def signedJet (c : J) : Cone k 3 →+* J :=
  coneEval k 3 ((jetMk k 5).comp C) (c*τ^4) (c*τ^4) (τ^3) (rxy k c)

theorem signedJet_coordinates (c : J) :
    signedJet k c (coneMk k 3 (Xc k)) = c*τ^4 ∧
    signedJet k c (coneMk k 3 (Yc k)) = c*τ^4 ∧
    signedJet k c (coneMk k 3 (Zc k)) = τ^3 := by simp [signedJet]

theorem actual_nonboundary (a b : J) :
    ((0 : J),-τ^3) ≠ (τ^4*b,-τ^4*a-τ^3*b) := by
  intro h
  have h4 := congrArg (fun p : J × J => coeff k 5 p.1 4) h
  have h3 := congrArg (fun p : J × J => coeff k 5 p.2 3) h
  change coeff k 5 0 4 = coeff k 5 (τ^4*b) 4 at h4
  change coeff k 5 (-τ^3) 3 = coeff k 5 (-τ^4*a - τ^3*b) 3 at h3
  rw [sub_eq_add_neg] at h3
  have en : -τ^4*a = -(τ^4*a) := by ring
  rw [en] at h3
  rw [coeff_zero,coeff_shift] at h4
  rw [coeff_neg,coeff_tpow,coeff_add,coeff_neg,coeff_neg,coeff_shift,coeff_shift] at h3
  change (0 : k) = coeff k 5 b 0 at h4
  change (-1 : k) = -0 + -(coeff k 5 b 0) at h3
  simp [← h4] at h3

theorem actual_zero_image (u v : J) (h : τ^3*v=0) :
    ∃ b : J, (τ^2*(τ^3*u),τ^2*v) = (0,-τ^3*b) := by
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective v
  change jetMk k 5 p = v at hp
  rw [← hp, t, ← map_pow, ← map_mul] at h
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hq' : (X : Polynomial k)^3*p = X^3*(X^2*q) := by rw [hq]; ring
  have e := mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero : (X : Polynomial k) ≠ 0)) hq'
  have ev : v = τ^2*(jetMk k 5 q) := by
    conv_lhs => rw [← hp,e,map_mul,map_pow]
    rfl
  refine ⟨-τ*(jetMk k 5 q),Prod.ext ?_ ?_⟩
  · change τ^2*(τ^3*u) = 0
    calc τ^2*(τ^3*u) = τ^5*u := by ring
      _ = 0 := by rw [t_nil,zero_mul]
  · change τ^2*v = -τ^3*(-τ*(jetMk k 5 q))
    rw [ev]
    ring

theorem actual_unit_witness :
    (-(τ^4*(-τ)),τ^4*1+τ^3*(-τ)) = ((0 : J),0) ∧
    (-(τ^3*τ^3)-τ^4*(-τ),τ^4*τ^3) = ((0 : J),0) ∧
    (τ^2*τ^3,τ^2*(-τ)) = ((0 : J),-τ^3) := by
  have h5 := t_nil k 5
  have h6 := t_power_zero k (by decide : 5 ≤ 6)
  have h7 := t_power_zero k (by decide : 5 ≤ 7)
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_,Prod.ext ?_ ?_⟩ <;> dsimp
  · calc -(τ^4*(-τ)) = τ^5 := by ring
      _ = 0 := h5
  · ring
  · calc -(τ^3*τ^3)-τ^4*(-τ) = -τ^6+τ^5 := by ring
      _ = 0 := by rw [h6,h5,neg_zero,zero_add]
  · calc τ^4*τ^3 = τ^7 := by ring
      _ = 0 := h7
  · calc τ^2*τ^3 = τ^5 := by ring
      _ = 0 := h5
  · ring

end Signed

#print axioms t_nil
#print axioms coeff_mk
#print axioms coeff_injective
#print axioms coeff_shift
#print axioms coneEval_mk
#print axioms signedJet_coordinates
#print axioms actual_nonboundary
#print axioms actual_zero_image
#print axioms actual_unit_witness
end AToricJetSpecialize419
