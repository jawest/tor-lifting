import AToricScalarTor419

namespace AToricSeriesTor419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicBundle419 AToricFixed419 AToricScalar419
open AToricHomologyTest419 AToricJetSpecialize419 AToricSymTests419 AToricSymJets419 AToricSymH1419
open AToricScalarTor419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n

/-- At a shift s beyond the base exponent r, the Tor arrow is annihilated
precisely when the defect c²−1 lies in the corresponding truncated ideal. -/
theorem shift_iff (c : J) (i : ℕ) :
    kills (τ^(p.r+i)) (mapOnScaleTor k p c 1) ↔ τ^p.e ∣ τ^i*(c^2-1) := by
  rw [intrinsic]
  refine (kills_coordinates (F1 k p c) (τ^(p.r+i)) (ciso (jet k p c))
    (ciso (jet k p c)) (ciso (jet k p c)) (ciso (jet k p c))
    (A k p c) (B k p c) (W k p) (wireS k p c) (wireT k p c) (wireW k p c)).trans ?_
  have ha : τ^p.a*τ^p.s=τ^p.b := (pow_add ..).symm
  have hb : τ^p.r*τ^p.h=τ^p.b := by rw [← pow_add,r_plus_q]
  have hs : τ^p.r*τ^p.s=τ^p.a := by rw [← pow_add,r_plus_d]
  have hnb : p.n-p.b=p.e := by unfold Bounds.n; omega
  have hna : p.n-p.a=p.s+p.e := by unfold Bounds.n Bounds.b; omega
  have hbn : p.b≤p.n := (b_lt p).le
  have han : p.a≤p.n := by unfold Bounds.n Bounds.b; omega
  constructor
  · intro h
    obtain ⟨w,hw⟩ := h ((1:J),-(c*τ^p.s)) (special_cycle k p c)
    have hf := congrArg Prod.fst hw
    change 0*w.1+(c*τ^p.b)*w.2 = τ^(p.r+i)*(τ^p.h*1+0*(-(c*τ^p.s))) at hf
    rw [pow_add τ p.r i] at hf
    have he : τ^p.b*(c*w.2-τ^i)=0 := by
      linear_combination hf+τ^i*hb
    obtain ⟨u,hu⟩ := t_ann k p p.b hbn _ he
    rw [hnb] at hu
    have hg := congrArg Prod.snd hw
    change -(c*τ^p.b)*w.1+(-τ^p.a)*w.2 =
      τ^(p.r+i)*(0*(1:J)+1*(-(c*τ^p.s))) at hg
    rw [pow_add τ p.r i] at hg
    have hh : τ^p.a*(w.2-c*τ^i+c*τ^p.s*w.1)=0 := by
      linear_combination -hg+c*w.1*ha+c*τ^i*hs
    obtain ⟨v,hv⟩ := t_ann k p p.a han _ hh
    rw [hna,pow_add] at hv
    have hsp : τ^p.e*τ^(p.s-p.e)=τ^p.s := by
      rw [← pow_add,Nat.add_sub_of_le]
      exact p.hde
    refine ⟨u-c*τ^p.s*v+c^2*τ^(p.s-p.e)*w.1,?_⟩
    linear_combination hu-c*hv-c^2*w.1*hsp
  · rintro ⟨z,hz⟩ v hv
    obtain ⟨w,hw⟩ := decompose_cycle k p c v hv
    have he : τ^p.b*τ^p.e=0 := by rw [← pow_add]; exact t_nil k p.n
    have hdef : τ^p.b*(τ^i*(c^2-1))=0 := by rw [hz,← mul_assoc,he,zero_mul]
    have htail : τ^p.r * τ^(p.n-p.a)=τ^p.a*τ^p.e := by
      have hh := cancel_n p
      rw [hnb] at hh
      rw [← pow_add,← pow_add,hh]
    refine ⟨(0,c*τ^i*v.1-τ^(i+p.e)*w),Prod.ext ?_ ?_⟩
    · change 0*0+(c*τ^p.b)*(c*τ^i*v.1-τ^(i+p.e)*w)=τ^(p.r+i)*(τ^p.h*v.1+0*v.2)
      rw [pow_add τ p.r i,pow_add τ i p.e]
      linear_combination v.1*hdef-c*τ^i*w*he-v.1*τ^i*hb
    · change -(c*τ^p.b)*0+(-τ^p.a)*(c*τ^i*v.1-τ^(i+p.e)*w) =
        τ^(p.r+i)*(0*v.1+1*v.2)
      rw [hw,pow_add τ p.r i,pow_add τ i p.e]
      linear_combination (c*τ^i)*v.1*hs-w*τ^i*htail

#print axioms shift_iff
end AToricSeriesTor419
