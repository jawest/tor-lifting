import AToricImbTor419
import AToricScalarTor419

namespace AToricImbThreshold419
open AToricScalar419 AToricHomologyTest419 AToricJetSpecialize419 AToricSymTests419
open AToricImbJets419 AToricImbH1419 AToricImbTor419
universe u
variable (k : Type u) [Field k] (p : Bounds) (l : ℕ) (hl : l ≤ p.e)
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n
variable (w : (AToricSymTests419.J p k)ˣ)
local notation "ζ" => Units.val w
local notation "L" => ζ^p.j
local notation "G" => ζ^p.g

theorem not_killed_below (cx cy : J) (hy : IsUnit cy) (q : ℕ) (hq : q<p.r+l) :
    ¬kills (τ^q) (mapOnScaleTor k p l hl cx cy ζ 1) := by
  rw [intrinsic]
  intro h
  have hh := (kills_coordinates (F1 k p l hl cx cy ζ) (τ^q) (ciso (jet k p l hl cx cy ζ))
    (ciso (jet k p l hl cx cy ζ)) (ciso (jet k p l hl cx cy ζ)) (ciso (jet k p l hl cx cy ζ))
    (A k p l cx cy ζ) (B k p l cx cy ζ) (W k p ζ)
    (wireS k p l hl cx cy ζ) (wireT k p l hl cx cy ζ) (wireW k p l hl cx cy ζ)).mp h
  have hsl : l≤p.s := hl.trans p.hde
  have han : p.a≤p.n := by unfold Bounds.n Bounds.b; omega
  have hna : τ^p.a*τ^(p.n-p.a)=0 := by
    rw [←pow_add,Nat.add_sub_of_le han]
    exact t_nil k p.n
  have hn' : p.b-l+(p.n-p.a)=p.n+(p.s-l) := by
    unfold Bounds.n Bounds.b
    omega
  have hcy : τ^(p.b-l)*τ^(p.n-p.a)=0 := by
    rw [←pow_add,hn',pow_add,t_nil,zero_mul]
  have hv : A k p l cx cy ζ ((0:J),τ^(p.n-p.a))=0 := by
    apply Prod.ext
    · change 0*0+(-(cy*τ^(p.b-l)))*τ^(p.n-p.a)=0
      linear_combination -cy*hcy
    · change (cx*τ^(p.b+l))*0+(τ^p.a*L)*τ^(p.n-p.a)=0
      linear_combination L*hna
  obtain ⟨v,hv'⟩ := hh ((0:J),τ^(p.n-p.a)) hv
  have hf := congrArg Prod.fst hv'
  change 0*v.1+(cy*τ^(p.b-l))*v.2=τ^q*((τ^p.h*G)*0+0*τ^(p.n-p.a)) at hf
  obtain ⟨Y,hY⟩ := hy
  have hunit : cy*(Units.val (Y⁻¹))=1 := by
    rw [←hY]
    exact Units.mul_inv _
  have hy₀ : τ^(p.b-l)*v.2=0 := by
    linear_combination (Units.val (Y⁻¹))*hf-τ^(p.b-l)*v.2*hunit
  have hn : p.b-l≤p.n := by have hN:=b_lt p; omega
  obtain ⟨b,hb⟩ := AToricScalarTor419.t_ann k p (p.b-l) hn _ hy₀
  have hep : p.n-(p.b-l)=p.e+l := by
    have hlt : l≤p.b := by unfold Bounds.b; omega
    unfold Bounds.n
    omega
  rw [hep] at hb
  have hs := congrArg Prod.snd hv'
  change -(cx*τ^(p.b+l))*v.1+(-(τ^p.a*L))*v.2 =
    τ^q*(0*0+1*τ^(p.n-p.a)) at hs
  rw [hb] at hs
  have hPow₁ : τ^(p.a+p.e+l)*τ^(p.s-p.e)=τ^(p.b+l) := by
    have he : p.e≤p.s := p.hde
    rw [←pow_add]; congr 1; unfold Bounds.b; omega
  have hPow₂ : τ^(p.a+p.e+l)=τ^p.a*τ^(p.e+l) := by
    rw [←pow_add]; congr 1; omega
  have hshow : τ^(q+(p.n-p.a)) =
      τ^(p.a+p.e+l)*(-cx*τ^(p.s-p.e)*v.1-L*b) := by
    rw [pow_add]
    linear_combination -hs+cx*v.1*hPow₁+L*b*hPow₂
  have hbound : q+(p.n-p.a)<p.a+p.e+l := by
    have h := r_plus_d p
    unfold Bounds.n Bounds.b
    omega
  have hbound' : p.a+p.e+l≤p.n := by unfold Bounds.n Bounds.b; omega
  let i : Fin p.n := ⟨q+(p.n-p.a),hbound.trans_le hbound'⟩
  have heq := congrArg (fun v : J => coeff k p.n v i) hshow
  change coeff k p.n (τ^(q+(p.n-p.a))) i =
    coeff k p.n (τ^(p.a+p.e+l)*(-cx*τ^(p.s-p.e)*v.1-L*b)) i at heq
  rw [coeff_tpow,if_pos rfl,coeff_shift,if_neg (Nat.not_le_of_gt hbound)] at heq
  exact one_ne_zero heq

theorem full_criterion (cx cy : J) (hy : IsUnit cy) (q : ℕ) :
    kills (τ^q) (mapOnScaleTor k p l hl cx cy ζ 1) ↔
      p.r+l≤q ∧ τ^p.e ∣ τ^(q-p.r)*(cx*cy-ζ^p.m) := by
  by_cases hq : p.r+l≤q
  · have hr : p.r≤q := by omega
    have hq' : l≤q-p.r := by omega
    nth_rewrite 1 [← Nat.add_sub_of_le hr]
    rw [shift_iff k p l hl w cx cy (q-p.r) hq']
    simp [hq]
  · exact ⟨fun h => (not_killed_below k p l hl w cx cy hy q (Nat.lt_of_not_ge hq) h).elim,
      fun h => (hq h.1).elim⟩

#print axioms not_killed_below
#print axioms full_criterion
end AToricImbThreshold419
