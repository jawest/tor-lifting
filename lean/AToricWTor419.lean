import AToricWH1419

namespace AToricWTor419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicBundle419 AToricFixed419 AToricScalar419
open AToricHomologyTest419 AToricJetSpecialize419 AToricSymTests419
open AToricWJets419 AToricWH1419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n
variable (w : (AToricSymTests419.J p k)ˣ)
local notation "ζ" => (Units.val w)
local notation "L" => ζ^p.j
local notation "G" => ζ^p.g
local notation "σ" => (Units.val ((w^p.j)⁻¹))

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

theorem pivot_unit : σ*L=1 := by
  change σ*(↑(w^p.j) : J)=1
  exact Units.inv_mul (w^p.j)

theorem pivot_product : L^2*G=ζ^p.m := by
  rw [← pow_mul,← pow_add]
  congr 1
  unfold Bounds.m
  omega

theorem scaled_cycle (cx cy : J) : A k p cx cy ζ ((1:J),-(cx*τ^p.s*σ))=0 := by
  have ha : τ^p.a*τ^p.s=τ^p.b := (pow_add ..).symm
  have hz : τ^(p.b+p.s)=0 := power_zero p k _ (shear_bound p)
  rw [pow_add] at hz
  have hi := pivot_unit k p w
  apply Prod.ext
  · change 0*(1:J)+(-(cy*τ^p.b))*(-(cx*τ^p.s*σ))=0
    linear_combination cx*cy*σ*hz
  · change (cx*τ^p.b)*1+(τ^p.a*L)*(-(cx*τ^p.s*σ))=0
    linear_combination -cx*ha-cx*τ^p.a*τ^p.s*hi

theorem scaled_decompose (cx cy : J) (v : J × J) (hv : A k p cx cy ζ v=0) :
    ∃ q : J, v.2=-(cx*τ^p.s*σ)*v.1+τ^(p.n-p.a)*q := by
  have he := congrArg Prod.snd hv
  change (cx*τ^p.b)*v.1+(τ^p.a*L)*v.2=0 at he
  have ha : τ^p.a*τ^p.s=τ^p.b := (pow_add ..).symm
  have hi := pivot_unit k p w
  have h0 : τ^p.a*(v.2+(cx*τ^p.s*σ)*v.1)=0 := by
    linear_combination σ*he+cx*σ*v.1*ha-τ^p.a*v.2*hi
  have han : p.a≤p.n := by unfold Bounds.n Bounds.b; omega
  obtain ⟨q,hq⟩ := t_ann k p p.a han _ h0
  refine ⟨q,?_⟩
  linear_combination hq

theorem shift_iff (cx cy : J) (i : ℕ) :
    kills (τ^(p.r+i)) (mapOnScaleTor k p cx cy ζ 1) ↔ τ^p.e ∣ τ^i*(cx*cy-ζ^p.m) := by
  rw [intrinsic]
  refine (kills_coordinates (F1 k p cx cy ζ) (τ^(p.r+i)) (ciso (jet k p cx cy ζ))
    (ciso (jet k p cx cy ζ)) (ciso (jet k p cx cy ζ)) (ciso (jet k p cx cy ζ))
    (A k p cx cy ζ) (B k p cx cy ζ) (W k p ζ)
    (wireS k p cx cy ζ) (wireT k p cx cy ζ) (wireW k p cx cy ζ)).trans ?_
  have ha : τ^p.a*τ^p.s=τ^p.b := (pow_add ..).symm
  have hb : τ^p.r*τ^p.h=τ^p.b := by rw [← pow_add,r_plus_q]
  have hs : τ^p.r*τ^p.s=τ^p.a := by rw [← pow_add,r_plus_d]
  have hnb : p.n-p.b=p.e := by unfold Bounds.n; omega
  have hna : p.n-p.a=p.s+p.e := by unfold Bounds.n Bounds.b; omega
  have hbn : p.b≤p.n := (b_lt p).le
  have han : p.a≤p.n := by unfold Bounds.n Bounds.b; omega
  have hi := pivot_unit k p w
  have hm := pivot_product k p w
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h ((1:J),-(cx*τ^p.s*σ)) (scaled_cycle k p w cx cy)
    have hf := congrArg Prod.fst hv
    change 0*v.1+(cy*τ^p.b)*v.2 = τ^(p.r+i)*((τ^p.h*G)*1+0*(-(cx*τ^p.s*σ))) at hf
    rw [pow_add τ p.r i] at hf
    have he : τ^p.b*(cy*v.2-τ^i*G)=0 := by
      linear_combination hf+τ^i*G*hb
    obtain ⟨u,hu⟩ := t_ann k p p.b hbn _ he
    rw [hnb] at hu
    have hg := congrArg Prod.snd hv
    change -(cx*τ^p.b)*v.1+(-(τ^p.a*L))*v.2 =
      τ^(p.r+i)*(0*(1:J)+1*(-(cx*τ^p.s*σ))) at hg
    rw [pow_add τ p.r i] at hg
    have hh : τ^p.a*(L*v.2-cx*τ^i*σ+cx*τ^p.s*v.1)=0 := by
      linear_combination -hg+cx*v.1*ha+cx*τ^i*σ*hs
    obtain ⟨q,hq⟩ := t_ann k p p.a han _ hh
    rw [hna,pow_add] at hq
    have hsp : τ^p.e*τ^(p.s-p.e)=τ^p.s := by
      rw [← pow_add,Nat.add_sub_of_le]
      exact p.hde
    refine ⟨L^2*u-cy*L*τ^p.s*q+cx*cy*L*τ^(p.s-p.e)*v.1,?_⟩
    linear_combination L^2*hu-cy*L*hq-cx*cy*L*v.1*hsp-cx*cy*τ^i*hi+τ^i*hm
  · rintro ⟨q,hq⟩ v hv
    obtain ⟨z,hz⟩ := scaled_decompose k p w cx cy v hv
    have he : τ^p.b*τ^p.e=0 := by rw [← pow_add]; exact t_nil k p.n
    have hdef : τ^p.b*(τ^i*(cx*cy-ζ^p.m))=0 := by rw [hq,← mul_assoc,he,zero_mul]
    have htail : τ^p.r * τ^(p.n-p.a)=τ^p.a*τ^p.e := by
      have hh := cancel_n p
      rw [hnb] at hh
      rw [← pow_add,← pow_add,hh]
    have hσ : L*σ^2=σ := by linear_combination σ*hi
    have hG : σ^2*ζ^p.m=G := by
      calc σ^2*ζ^p.m = σ^2*(L^2*G) := by rw [hm]
        _ = (σ*L)^2*G := by ring
        _ = G := by rw [hi,one_pow,one_mul]
    refine ⟨(0,cx*τ^i*σ^2*v.1-τ^(i+p.e)*σ*z),Prod.ext ?_ ?_⟩
    · change 0*0+(cy*τ^p.b)*(cx*τ^i*σ^2*v.1-τ^(i+p.e)*σ*z) =
        τ^(p.r+i)*((τ^p.h*G)*v.1+0*v.2)
      rw [pow_add τ p.r i,pow_add τ i p.e]
      linear_combination σ^2*v.1*hdef+τ^p.b*τ^i*v.1*hG-cy*τ^i*σ*z*he-τ^i*G*v.1*hb
    · change -(cx*τ^p.b)*0+(-(τ^p.a*L))*(cx*τ^i*σ^2*v.1-τ^(i+p.e)*σ*z) =
        τ^(p.r+i)*(0*v.1+1*v.2)
      rw [hz,pow_add τ p.r i,pow_add τ i p.e]
      linear_combination cx*τ^i*σ*v.1*hs-cx*τ^p.a*τ^i*v.1*hσ+τ^p.a*τ^i*τ^p.e*z*hi-τ^i*z*htail

#print axioms pivot_unit
#print axioms pivot_product
#print axioms scaled_cycle
#print axioms scaled_decompose
#print axioms shift_iff
end AToricWTor419
