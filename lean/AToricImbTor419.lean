import AToricImbH1419
import AToricWTor419

namespace AToricImbTor419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicBundle419 AToricFixed419 AToricScalar419
open AToricHomologyTest419 AToricJetSpecialize419 AToricSymTests419
open AToricImbJets419 AToricImbH1419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n
variable (l : ℕ) (hl : l≤p.e) (w : (AToricSymTests419.J p k)ˣ)
local notation "ζ" => Units.val w
local notation "L" => ζ^p.j
local notation "G" => ζ^p.g
local notation "σ" => Units.val ((w^p.j)⁻¹)

private theorem t_ann (i : ℕ) (hi : i≤p.n) (v : J) (h : τ^i*v=0) :
    ∃ q : J, v=τ^(p.n-i)*q := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective v
  change jetMk k p.n a = v at ha
  rw [← ha,t,← map_pow,← map_mul] at h
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have e : (Polynomial.X : Polynomial k)^i*a = Polynomial.X^i*(Polynomial.X^(p.n-i)*q) := by
    rw [hq,← mul_assoc,← pow_add,Nat.add_sub_of_le hi]
  have e' := mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_ne_zero :
    (Polynomial.X : Polynomial k) ≠ 0)) e
  refine ⟨jetMk k p.n q,?_⟩
  conv_lhs => rw [← ha,e',map_mul,map_pow]
  rfl

include hl in
theorem imbalanced_cycle (cx cy : J) :
    A k p l cx cy ζ ((1:J),-(cx*τ^(p.s+l)*σ))=0 := by
  have ha : τ^p.a*τ^(p.s+l)=τ^(p.b+l) := by
    rw [← pow_add]
    congr 1
    unfold Bounds.b
    omega
  have hz : τ^(p.b-l)*τ^(p.s+l)=0 := by
    rw [← pow_add,t_power_zero]
    have hs : p.e≤p.s := p.hde
    unfold Bounds.n Bounds.b
    omega
  have hi := AToricWTor419.pivot_unit k p w
  apply Prod.ext
  · change 0*(1:J)+(-(cy*τ^(p.b-l)))*(-(cx*τ^(p.s+l)*σ))=0
    linear_combination cx*cy*σ*hz
  · change (cx*τ^(p.b+l))*1+(τ^p.a*L)*(-(cx*τ^(p.s+l)*σ))=0
    linear_combination -cx*ha-cx*τ^p.a*τ^(p.s+l)*hi

theorem imbalanced_decompose (cx cy : J) (v : J × J) (hv : A k p l cx cy ζ v=0) :
    ∃ q : J, v.2=-(cx*τ^(p.s+l)*σ)*v.1+τ^(p.n-p.a)*q := by
  have he := congrArg Prod.snd hv
  change (cx*τ^(p.b+l))*v.1+(τ^p.a*L)*v.2=0 at he
  have ha : τ^p.a*τ^(p.s+l)=τ^(p.b+l) := by
    rw [← pow_add]; congr 1; unfold Bounds.b; omega
  have hi := AToricWTor419.pivot_unit k p w
  have h0 : τ^p.a*(v.2+(cx*τ^(p.s+l)*σ)*v.1)=0 := by
    linear_combination σ*he+cx*σ*v.1*ha-τ^p.a*v.2*hi
  have han : p.a≤p.n := by unfold Bounds.n Bounds.b; omega
  obtain ⟨q,hq⟩ := t_ann k p p.a han _ h0
  refine ⟨q,?_⟩
  linear_combination hq

include hl in
theorem dvd_shift_cancel (z : J) :
    τ^(p.e+l) ∣ τ^l*z ↔ τ^p.e ∣ z := by
  constructor
  · rintro ⟨r,hr⟩
    rw [pow_add] at hr
    have hh : τ^l*(z-τ^p.e*r)=0 := by linear_combination hr
    have hn : l≤p.n := by unfold Bounds.n; omega
    obtain ⟨q,hq⟩ := t_ann k p l hn _ hh
    have hne : p.e≤p.n-l := by
      have hd : p.e≤p.s := p.hde
      unfold Bounds.n Bounds.b
      omega
    have hx : τ^p.e*τ^(p.n-l-p.e)=τ^(p.n-l) := by
      rw [← pow_add,Nat.add_sub_of_le hne]
    refine ⟨r+τ^(p.n-l-p.e)*q,?_⟩
    linear_combination hq-q*hx
  · rintro ⟨q,hq⟩
    refine ⟨q,?_⟩
    rw [hq,pow_add]
    ring

theorem shift_iff (cx cy : J) (i : ℕ) (hi₀ : l ≤ i) :
    kills (τ^(p.r+i)) (mapOnScaleTor k p l hl cx cy ζ 1) ↔ τ^p.e ∣ τ^i*(cx*cy-ζ^p.m) := by
  rw [intrinsic]
  refine (kills_coordinates (F1 k p l hl cx cy ζ) (τ^(p.r+i)) (ciso (jet k p l hl cx cy ζ))
    (ciso (jet k p l hl cx cy ζ)) (ciso (jet k p l hl cx cy ζ)) (ciso (jet k p l hl cx cy ζ))
    (A k p l cx cy ζ) (B k p l cx cy ζ) (W k p ζ)
    (wireS k p l hl cx cy ζ) (wireT k p l hl cx cy ζ) (wireW k p l hl cx cy ζ)).trans ?_
  have ha : τ^p.a*τ^(p.s+l)=τ^(p.b+l) := by
    rw [← pow_add]; congr 1; unfold Bounds.b; omega
  have hb : τ^p.r*τ^p.h=τ^p.b := by rw [← pow_add,r_plus_q]
  have hs : τ^p.r*τ^(p.s+l)=τ^p.a*τ^l := by rw [pow_add,←mul_assoc,←pow_add,r_plus_d]
  have hlb : l≤p.b := by have hx : p.e≤p.s := p.hde; unfold Bounds.b; omega
  have hbl : τ^(p.b-l)*τ^l=τ^p.b := by rw [←pow_add,Nat.sub_add_cancel hlb]
  have hnb : p.n-(p.b-l)=p.e+l := by unfold Bounds.n; omega
  have hna : p.n-p.a=p.s+p.e := by unfold Bounds.n Bounds.b; omega
  have hbn : p.b-l≤p.n := by have h:=b_lt p; omega
  have han : p.a≤p.n := by unfold Bounds.n Bounds.b; omega
  have hi := AToricWTor419.pivot_unit k p w
  have hm := AToricWTor419.pivot_product k p w
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h ((1:J),-(cx*τ^(p.s+l)*σ)) (imbalanced_cycle k p l hl w cx cy)
    have hf := congrArg Prod.fst hv
    change 0*v.1+(cy*τ^(p.b-l))*v.2 =
      τ^(p.r+i)*((τ^p.h*G)*1+0*(-(cx*τ^(p.s+l)*σ))) at hf
    rw [pow_add τ p.r i] at hf
    have he : τ^(p.b-l)*(cy*v.2-τ^i*τ^l*G)=0 := by
      linear_combination hf+τ^i*G*hb-τ^i*G*hbl
    obtain ⟨u,hu⟩ := t_ann k p (p.b-l) hbn _ he
    rw [hnb] at hu
    have hg := congrArg Prod.snd hv
    change -(cx*τ^(p.b+l))*v.1+(-(τ^p.a*L))*v.2 =
      τ^(p.r+i)*(0*(1:J)+1*(-(cx*τ^(p.s+l)*σ))) at hg
    rw [pow_add τ p.r i] at hg
    have hh : τ^p.a*(L*v.2-cx*τ^i*τ^l*σ+cx*τ^(p.s+l)*v.1)=0 := by
      linear_combination -hg+cx*v.1*ha+cx*τ^i*σ*hs
    obtain ⟨q,hq⟩ := t_ann k p p.a han _ hh
    rw [hna] at hq
    have hsl : l≤p.s := hl.trans p.hde
    have hp1 : τ^(p.e+l)*τ^(p.s-l)=τ^(p.s+p.e) := by
      rw [←pow_add]; congr 1; omega
    have hp2 : τ^(p.e+l)*τ^(p.s-p.e)=τ^(p.s+l) := by
      rw [←pow_add]; congr 1; have hh₀ : p.e≤p.s := p.hde; omega
    apply (dvd_shift_cancel k p l hl _).mp
    refine ⟨L^2*u-cy*L*τ^(p.s-l)*q+cx*cy*L*τ^(p.s-p.e)*v.1,?_⟩
    linear_combination
      L^2*hu-cy*L*hq-cx*cy*L*v.1*hp2+cy*L*q*hp1-cx*cy*τ^i*τ^l*hi+τ^i*τ^l*hm
  · rintro ⟨q,hq⟩ v hv
    obtain ⟨z,hz⟩ := imbalanced_decompose k p l w cx cy v hv
    have he : τ^p.b*τ^p.e=0 := by rw [← pow_add]; exact t_nil k p.n
    have hdef : τ^p.b*(τ^i*(cx*cy-ζ^p.m))=0 := by rw [hq,← mul_assoc,he,zero_mul]
    have htail : τ^p.r * τ^(p.n-p.a)=τ^p.a*τ^p.e := by
      have hh := cancel_n p
      have hbb : p.n-p.b=p.e := by unfold Bounds.n; omega
      rw [hbb] at hh
      rw [← pow_add,← pow_add,hh]
    have hσ : L*σ^2=σ := by linear_combination σ*hi
    have hG : σ^2*ζ^p.m=G := by
      calc σ^2*ζ^p.m = σ^2*(L^2*G) := by rw [hm]
        _ = (σ*L)^2*G := by ring
        _ = G := by rw [hi,one_pow,one_mul]
    have hnil : τ^(p.b-l)*τ^(i+p.e)=0 := by
      rw [← pow_add,t_power_zero]
      unfold Bounds.n
      omega
    refine ⟨(0,cx*τ^i*τ^l*σ^2*v.1-τ^(i+p.e)*σ*z),Prod.ext ?_ ?_⟩
    · change 0*0+(cy*τ^(p.b-l))*(cx*τ^i*τ^l*σ^2*v.1-τ^(i+p.e)*σ*z) =
        τ^(p.r+i)*((τ^p.h*G)*v.1+0*v.2)
      rw [pow_add τ p.r i]
      linear_combination
        σ^2*v.1*hdef+τ^p.b*τ^i*v.1*hG-cy*σ*z*hnil-τ^i*G*v.1*hb+cx*cy*τ^i*σ^2*v.1*hbl
    · change -(cx*τ^(p.b+l))*0+(-(τ^p.a*L))*(cx*τ^i*τ^l*σ^2*v.1-τ^(i+p.e)*σ*z) =
        τ^(p.r+i)*(0*v.1+1*v.2)
      rw [hz,pow_add τ p.r i,pow_add τ i p.e]
      linear_combination
        cx*τ^i*σ*v.1*hs-cx*τ^p.a*τ^i*τ^l*v.1*hσ+τ^p.a*τ^i*τ^p.e*z*hi-τ^i*z*htail

#print axioms imbalanced_cycle
#print axioms imbalanced_decompose
#print axioms dvd_shift_cancel
#print axioms shift_iff
end AToricImbTor419
