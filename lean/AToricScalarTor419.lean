import AToricSymThreshold419

namespace AToricScalarTor419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicBundle419 AToricFixed419 AToricScalar419
open AToricHomologyTest419 AToricJetSpecialize419 AToricSymTests419 AToricSymJets419 AToricSymH1419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n

noncomputable def scalar : k →+* J := (jetMk k p.n).comp Polynomial.C
local notation "κ" => scalar k p

theorem coeff_const_mul (c : k) (v : J) (i : Fin p.n) :
    coeff k p.n (κ c*v) i = c*coeff k p.n v i := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective v
  change coeff k p.n (jetMk k p.n (Polynomial.C c)*jetMk k p.n f) i = c*coeff k p.n (jetMk k p.n f) i
  rw [← map_mul,coeff_mk,coeff_mk,Polynomial.coeff_C_mul]

theorem scalar_xy_order (c : k) (hc : c ≠ 0) :
    coeff k p.n (κ c*τ^p.b) ⟨p.b,b_lt p⟩ ≠ 0 ∧
      ∀ i : Fin p.n, i.val<p.b → coeff k p.n (κ c*τ^p.b) i=0 := by
  rw [coeff_const_mul,coeff_tpow]
  refine ⟨?_,?_⟩
  · simpa using hc
  · intro i hi
    rw [coeff_const_mul,coeff_tpow,if_neg (Nat.ne_of_gt hi),mul_zero]

theorem special_cycle (c : J) : A k p c ((1:J),-(c*τ^p.s))=0 := by
  have ha : τ^p.a*τ^p.s = τ^p.b := (pow_add ..).symm
  have hz : τ^(p.b+p.s)=0 := power_zero p k _ (shear_bound p)
  rw [pow_add] at hz
  apply Prod.ext
  · change 0*(1:J) + (-(c*τ^p.b))*(-(c*τ^p.s)) = 0
    linear_combination (c)^2*hz
  · change (c*τ^p.b)*1+τ^p.a*(-(c*τ^p.s))=0
    linear_combination -(c)*ha

theorem t_ann (l : ℕ) (hl : l≤p.n) (v : J) (h : τ^l*v=0) :
    ∃ w : J, v=τ^(p.n-l)*w := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective v
  change jetMk k p.n a = v at ha
  rw [← ha,t,← map_pow,← map_mul] at h
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have e : (Polynomial.X : Polynomial k)^l*a = Polynomial.X^l*(Polynomial.X^(p.n-l)*w) := by
    rw [hw,← mul_assoc,← pow_add,Nat.add_sub_of_le hl]
  have e' := mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_ne_zero :
    (Polynomial.X : Polynomial k) ≠ 0)) e
  refine ⟨jetMk k p.n w,?_⟩
  conv_lhs => rw [← ha,e',map_mul,map_pow]
  rfl

theorem decompose_cycle (c : J) (v : J × J) (hv : A k p c v=0) :
    ∃ w : J, v.2 = -(c*τ^p.s)*v.1+τ^(p.n-p.a)*w := by
  have h := congrArg Prod.snd hv
  change (c*τ^p.b)*v.1+τ^p.a*v.2=0 at h
  have ha : τ^p.a*τ^p.s=τ^p.b := (pow_add ..).symm
  have h0 : τ^p.a*(v.2+(c*τ^p.s)*v.1)=0 := by
    linear_combination h+c*v.1*ha
  have han : p.a≤p.n := by unfold Bounds.n Bounds.b; omega
  obtain ⟨w,hw⟩ := t_ann k p p.a han _ h0
  refine ⟨w,?_⟩
  linear_combination hw

theorem scalar_boundary_necessary (c : k)
    (w : J × J)
    (h : B k p (κ c) w=τ^p.r • W k p ((1:J),-(κ c*τ^p.s))) : c^2=1 := by
  let bidx : Fin p.n := ⟨p.b,b_lt p⟩
  let aidx : Fin p.n := ⟨p.a,by unfold Bounds.n Bounds.b; have e:=p.he; omega⟩
  let zidx : Fin p.n := ⟨0,by have e:=p.he; unfold Bounds.n; omega⟩
  have hf := congrArg Prod.fst h
  change 0*w.1+(κ c*τ^p.b)*w.2=τ^p.r*(τ^p.h*1+0*(-(κ c*τ^p.s))) at hf
  have hf' : κ c*(τ^p.b*w.2)=τ^p.b := by
    have hp := pow_add τ p.r p.h
    rw [r_plus_q] at hp
    linear_combination hf-hp
  have hfc := congrArg (fun u : J => coeff k p.n u bidx) hf'
  change coeff k p.n (κ c*(τ^p.b*w.2)) bidx=coeff k p.n (τ^p.b) bidx at hfc
  rw [coeff_const_mul,coeff_shift,if_pos (Nat.le_refl p.b),coeff_tpow,if_pos rfl] at hfc
  have hfc' : c*coeff k p.n w.2 zidx=1 := by simpa only [bidx,zidx,Nat.sub_self] using hfc
  have hs := congrArg Prod.snd h
  change -(κ c*τ^p.b)*w.1+(-τ^p.a)*w.2=
    τ^p.r*(0*(1:J)+1*(-(κ c*τ^p.s))) at hs
  have hs' : κ c*(τ^p.b*w.1)+τ^p.a*w.2=κ c*τ^p.a := by
    have hp := pow_add τ p.r p.s
    rw [r_plus_d] at hp
    linear_combination -hs-κ c*hp
  have hsc := congrArg (fun u : J => coeff k p.n u aidx) hs'
  change coeff k p.n (κ c*(τ^p.b*w.1)+τ^p.a*w.2) aidx =
    coeff k p.n (κ c*τ^p.a) aidx at hsc
  have hab : ¬ p.b≤aidx.val := by
    change ¬ p.b≤p.a
    have hpos : 0 < p.s := Nat.mul_pos p.hd p.hg
    unfold Bounds.b
    omega
  rw [coeff_add,coeff_const_mul,coeff_shift,if_neg hab,mul_zero,zero_add,
    coeff_shift,if_pos (Nat.le_refl p.a),coeff_const_mul,coeff_tpow,if_pos rfl,mul_one] at hsc
  have hsc' : coeff k p.n w.2 zidx=c := by simpa only [aidx,zidx,Nat.sub_self] using hsc
  rw [hsc',← pow_two] at hfc'
  exact hfc'

theorem scalar_kills_iff (c : k) :
    kills (τ^p.r) (mapOnScaleTor k p (κ c) 1) ↔ c^2=1 := by
  rw [intrinsic]
  refine (kills_coordinates (F1 k p (κ c)) (τ^p.r) (ciso (jet k p (κ c)))
    (ciso (jet k p (κ c))) (ciso (jet k p (κ c))) (ciso (jet k p (κ c)))
    (A k p (κ c)) (B k p (κ c)) (W k p)
    (wireS k p (κ c)) (wireT k p (κ c)) (wireW k p (κ c))).trans ?_
  constructor
  · intro h
    obtain ⟨w,hw⟩ := h ((1:J),-(κ c*τ^p.s)) (special_cycle k p (κ c))
    exact scalar_boundary_necessary k p c w hw
  · intro hc v hv
    obtain ⟨w,hw⟩ := decompose_cycle k p (κ c) v hv
    have hc' : (κ c)^2=1 := by rw [← map_pow,hc,map_one]
    have he := t_nil k p.n
    change τ^(p.b+p.e)=0 at he
    rw [pow_add] at he
    have hb := pow_add τ p.r p.h
    rw [r_plus_q] at hb
    have ha := pow_add τ p.r p.s
    rw [r_plus_d] at ha
    have hp : p.n-p.b=p.e := by unfold Bounds.n; omega
    have hcancel := cancel_n p
    rw [hp] at hcancel
    have htail : τ^p.r * τ^(p.n-p.a) = τ^p.a*τ^p.e := by
      rw [← pow_add,← pow_add,hcancel]
    refine ⟨(0,κ c*v.1-τ^p.e*w),Prod.ext ?_ ?_⟩
    · change 0*0+(κ c*τ^p.b)*(κ c*v.1-τ^p.e*w)=τ^p.r*(τ^p.h*v.1+0*v.2)
      linear_combination τ^p.b*v.1*hc'-κ c*w*he+v.1*hb
    · change -(κ c*τ^p.b)*0+(-τ^p.a)*(κ c*v.1-τ^p.e*w) =
        τ^p.r*(0*v.1+1*v.2)
      rw [hw]
      linear_combination -(κ c)*v.1*ha-w*htail

#print axioms coeff_const_mul
#print axioms scalar_xy_order
#print axioms special_cycle
#print axioms decompose_cycle
#print axioms scalar_boundary_necessary
#print axioms scalar_kills_iff
end AToricScalarTor419
