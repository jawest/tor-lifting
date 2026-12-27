import AToricScalarTor419
import AToricMixedH1419

namespace AToricMixedTor419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicBundle419 AToricFixed419 AToricScalar419
open AToricHomologyTest419 AToricJetSpecialize419 AToricSymTests419 AToricMixedJets419 AToricMixedH1419
open AToricScalarTor419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n


theorem mixed_cycle (cx cy : J) : A k p cx cy ((1:J),-(cx*τ^p.s))=0 := by
  have ha : τ^p.a*τ^p.s = τ^p.b := (pow_add ..).symm
  have hz : τ^(p.b+p.s)=0 := power_zero p k _ (shear_bound p)
  rw [pow_add] at hz
  apply Prod.ext
  · change 0*(1:J) + (-(cy*τ^p.b))*(-(cx*τ^p.s)) = 0
    linear_combination (cx*cy)*hz
  · change (cx*τ^p.b)*1+τ^p.a*(-(cx*τ^p.s))=0
    linear_combination -cx*ha

theorem mixed_decompose (cx cy : J) (v : J × J) (hv : A k p cx cy v=0) :
    ∃ w : J, v.2 = -(cx*τ^p.s)*v.1+τ^(p.n-p.a)*w := by
  have h := congrArg Prod.snd hv
  change (cx*τ^p.b)*v.1+τ^p.a*v.2=0 at h
  have ha : τ^p.a*τ^p.s=τ^p.b := (pow_add ..).symm
  have h0 : τ^p.a*(v.2+(cx*τ^p.s)*v.1)=0 := by
    linear_combination h+cx*v.1*ha
  have han : p.a≤p.n := by unfold Bounds.n Bounds.b; omega
  obtain ⟨w,hw⟩ := t_ann k p p.a han _ h0
  refine ⟨w,?_⟩
  linear_combination hw

/-- At a shift s beyond the base exponent r, the Tor arrow is annihilated
precisely when the defect cx*cy−1 lies in the corresponding truncated ideal. -/
theorem shift_iff (cx cy : J) (i : ℕ) :
    kills (τ^(p.r+i)) (mapOnScaleTor k p cx cy 1) ↔ τ^p.e ∣ τ^i*(cx*cy-1) := by
  rw [intrinsic]
  refine (kills_coordinates (F1 k p cx cy) (τ^(p.r+i)) (ciso (jet k p cx cy))
    (ciso (jet k p cx cy)) (ciso (jet k p cx cy)) (ciso (jet k p cx cy))
    (A k p cx cy) (B k p cx cy) (W k p) (wireS k p cx cy) (wireT k p cx cy) (wireW k p cx cy)).trans ?_
  have ha : τ^p.a*τ^p.s=τ^p.b := (pow_add ..).symm
  have hb : τ^p.r*τ^p.h=τ^p.b := by rw [← pow_add,r_plus_q]
  have hs : τ^p.r*τ^p.s=τ^p.a := by rw [← pow_add,r_plus_d]
  have hnb : p.n-p.b=p.e := by unfold Bounds.n; omega
  have hna : p.n-p.a=p.s+p.e := by unfold Bounds.n Bounds.b; omega
  have hbn : p.b≤p.n := (b_lt p).le
  have han : p.a≤p.n := by unfold Bounds.n Bounds.b; omega
  constructor
  · intro h
    obtain ⟨w,hw⟩ := h ((1:J),-(cx*τ^p.s)) (mixed_cycle k p cx cy)
    have hf := congrArg Prod.fst hw
    change 0*w.1+(cy*τ^p.b)*w.2 = τ^(p.r+i)*(τ^p.h*1+0*(-(cx*τ^p.s))) at hf
    rw [pow_add τ p.r i] at hf
    have he : τ^p.b*(cy*w.2-τ^i)=0 := by
      linear_combination hf+τ^i*hb
    obtain ⟨u,hu⟩ := t_ann k p p.b hbn _ he
    rw [hnb] at hu
    have hg := congrArg Prod.snd hw
    change -(cx*τ^p.b)*w.1+(-τ^p.a)*w.2 =
      τ^(p.r+i)*(0*(1:J)+1*(-(cx*τ^p.s))) at hg
    rw [pow_add τ p.r i] at hg
    have hh : τ^p.a*(w.2-cx*τ^i+cx*τ^p.s*w.1)=0 := by
      linear_combination -hg+cx*w.1*ha+cx*τ^i*hs
    obtain ⟨v,hv⟩ := t_ann k p p.a han _ hh
    rw [hna,pow_add] at hv
    have hsp : τ^p.e*τ^(p.s-p.e)=τ^p.s := by
      rw [← pow_add,Nat.add_sub_of_le]
      exact p.hde
    refine ⟨u-cy*τ^p.s*v+(cx*cy)*τ^(p.s-p.e)*w.1,?_⟩
    linear_combination hu-cy*hv-(cx*cy)*w.1*hsp
  · rintro ⟨z,hz⟩ v hv
    obtain ⟨w,hw⟩ := mixed_decompose k p cx cy v hv
    have he : τ^p.b*τ^p.e=0 := by rw [← pow_add]; exact t_nil k p.n
    have hdef : τ^p.b*(τ^i*(cx*cy-1))=0 := by rw [hz,← mul_assoc,he,zero_mul]
    have htail : τ^p.r * τ^(p.n-p.a)=τ^p.a*τ^p.e := by
      have hh := cancel_n p
      rw [hnb] at hh
      rw [← pow_add,← pow_add,hh]
    refine ⟨(0,cx*τ^i*v.1-τ^(i+p.e)*w),Prod.ext ?_ ?_⟩
    · change 0*0+(cy*τ^p.b)*(cx*τ^i*v.1-τ^(i+p.e)*w)=τ^(p.r+i)*(τ^p.h*v.1+0*v.2)
      rw [pow_add τ p.r i,pow_add τ i p.e]
      linear_combination v.1*hdef-cy*τ^i*w*he-v.1*τ^i*hb
    · change -(cx*τ^p.b)*0+(-τ^p.a)*(cx*τ^i*v.1-τ^(i+p.e)*w) =
        τ^(p.r+i)*(0*v.1+1*v.2)
      rw [hw,pow_add τ p.r i,pow_add τ i p.e]
      linear_combination (cx*τ^i)*v.1*hs-w*τ^i*htail

#print axioms shift_iff
end AToricMixedTor419
