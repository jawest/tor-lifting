import AToricSymDepth419

namespace AToricSymThreshold419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicBundle419 AToricFixed419 AToricScalar419
open AToricHomologyTest419 AToricJetSpecialize419 AToricSymTests419 AToricSymJets419 AToricSymH1419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n

private theorem below_power (l b : ℕ) (hlb : l < b) (hln : l < p.n) (x : J) :
    τ^l ≠ τ^b*x := by
  intro h
  have h' := congrArg (fun y : J => coeff k p.n y ⟨l,hln⟩) h
  change coeff k p.n (τ^l) _ = coeff k p.n (τ^b*x) _ at h'
  rw [coeff_tpow,coeff_shift,if_neg (Nat.not_le_of_gt hlb)] at h'
  simp at h'

private theorem pow_nonzero (l : ℕ) (hl : l < p.n) : τ^l ≠ 0 := by
  simpa only [mul_zero] using (below_power k p l (l+1) (Nat.lt_succ_self _) hl (0 : J))

private theorem t_ann (l : ℕ) (hl : l≤p.n) (v : J) (h : τ^l*v=0) :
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

theorem zero_threshold (l : ℕ) :
    kills (τ^l) (mapOnScaleTor k p 0 1) ↔ p.r+p.e≤l := by
  rw [intrinsic]
  refine (kills_coordinates (F1 k p 0) (τ^l) (ciso (jet k p 0))
    (ciso (jet k p 0)) (ciso (jet k p 0)) (ciso (jet k p 0))
    (A k p 0) (B k p 0) (W k p) (wireS k p 0) (wireT k p 0) (wireW k p 0)).trans ?_
  have hp : p.r+p.h=p.b := r_plus_q p
  constructor
  · intro h
    by_contra hlt
    have hn : l+p.h<p.n := by unfold Bounds.n; omega
    have hcyc : A k p 0 ((1 : J),0) = 0 := by simp [A,matrix]
    obtain ⟨w,hw⟩ := h ((1 : J),0) hcyc
    have e := congrArg Prod.fst hw
    apply pow_nonzero k p _ hn
    simpa [A,B,W,matrix,smul_eq_mul,← pow_add] using e.symm
  · intro hl
    intro v hv
    have ha : p.a≤p.n := by unfold Bounds.n Bounds.b; omega
    have h0 : τ^p.a*v.2=0 := by
      simpa [A,matrix] using congrArg Prod.snd hv
    obtain ⟨z,hz⟩ := t_ann k p p.a ha v.2 h0
    have hn : p.n≤l+p.h := by unfold Bounds.n; omega
    have hx : p.a≤l+(p.n-p.a) := by
      have hr := r_plus_d p
      unfold Bounds.n Bounds.b
      omega
    refine ⟨(0,-(τ^(l+(p.n-p.a)-p.a)*z)),?_⟩
    symm
    apply Prod.ext
    · change τ^l * (τ^p.h*v.1+0*v.2) = 0*0+(0*τ^p.b)*_
      simp [← mul_assoc,← pow_add,power_zero p k _ hn]
    · change τ^l * (0*v.1+1*v.2) = -(0*τ^p.b)*0 +
        (-τ^p.a)*(-(τ^(l+(p.n-p.a)-p.a)*z))
      rw [hz]
      simp only [zero_mul,one_mul,zero_add,neg_zero,neg_mul_neg]
      have h1 : τ^l * τ^(p.n-p.a) = τ^(l+(p.n-p.a)) := (pow_add ..).symm
      have h2 : τ^p.a * τ^(l+(p.n-p.a)-p.a) = τ^(l+(p.n-p.a)) := by
        rw [← pow_add,Nat.add_sub_of_le hx]
      linear_combination z*h1-z*h2

theorem unit_threshold (l : ℕ) :
    kills (τ^l) (mapOnScaleTor k p 1 1) ↔ p.r≤l := by
  have hp : p.r+p.h=p.b := r_plus_q p
  constructor
  · rw [intrinsic]
    intro h
    by_contra hlt
    have hlb : l+p.h<p.b := by omega
    have hln : l+p.h<p.n := hlb.trans (b_lt p)
    have hcyc : A k p 1 ((1 : J),-τ^p.s) = 0 := by
      have ha : τ^p.a*τ^p.s=τ^p.b := (pow_add ..).symm
      have hz : τ^(p.b+p.s)=0 := power_zero p k _ (shear_bound p)
      apply Prod.ext
      · change 0*(1:J) + (-(1*τ^p.b))*(-τ^p.s) = 0
        rw [pow_add] at hz
        linear_combination hz
      · change (1*τ^p.b)*1 + τ^p.a*(-τ^p.s) = 0
        linear_combination -ha
    have hh := (kills_coordinates (F1 k p 1) (τ^l) (ciso (jet k p 1))
      (ciso (jet k p 1)) (ciso (jet k p 1)) (ciso (jet k p 1))
      (A k p 1) (B k p 1) (W k p) (wireS k p 1) (wireT k p 1) (wireW k p 1)).mp h
    obtain ⟨w,hw⟩ := hh ((1 : J),-τ^p.s) hcyc
    have e := congrArg Prod.fst hw
    apply below_power k p _ _ hlb hln w.2
    simpa [B,W,matrix,smul_eq_mul,← pow_add] using e.symm
  · intro h
    have h0 := (tor_distinguishes k p).2
    intro x
    rw [← Nat.sub_add_cancel h, pow_add, mul_smul, h0 x,smul_zero]

#print axioms zero_threshold
#print axioms unit_threshold
end AToricSymThreshold419
