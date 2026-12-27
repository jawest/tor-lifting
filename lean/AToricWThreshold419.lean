import AToricWTor419

namespace AToricWThreshold419
open AToricScalar419 AToricHomologyTest419 AToricJetSpecialize419 AToricSymTests419
open AToricWJets419 AToricWH1419 AToricWTor419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n
variable (w : (AToricSymTests419.J p k)ˣ)
local notation "ζ" => Units.val w
local notation "G" => ζ^p.g
local notation "σ" => Units.val ((w^p.j)⁻¹)

theorem not_killed_below (cx cy : J) (l : ℕ) (hl : l<p.r) :
    ¬kills (τ^l) (mapOnScaleTor k p cx cy ζ 1) := by
  rw [intrinsic]
  intro hf
  have hc := (kills_coordinates (F1 k p cx cy ζ) (τ^l) (ciso (jet k p cx cy ζ))
    (ciso (jet k p cx cy ζ)) (ciso (jet k p cx cy ζ)) (ciso (jet k p cx cy ζ))
    (A k p cx cy ζ) (B k p cx cy ζ) (W k p ζ)
    (wireS k p cx cy ζ) (wireT k p cx cy ζ) (wireW k p cx cy ζ)).mp hf
  obtain ⟨v,hv⟩ := hc ((1:J),-(cx*τ^p.s*σ)) (scaled_cycle k p w cx cy)
  have hh := congrArg Prod.fst hv
  change 0*v.1+(cy*τ^p.b)*v.2=τ^l*((τ^p.h*G)*1+0*(-(cx*τ^p.s*σ))) at hh
  let g : J := Units.val ((w^p.g)⁻¹)
  have hg : G*g=1 := by
    change (Units.val (w^p.g))*g=1
    exact Units.mul_inv (w^p.g)
  have hb : τ^(l+p.h)=τ^p.b*(cy*v.2*g) := by
    rw [pow_add]
    linear_combination -g*hh-τ^l*τ^p.h*hg
  have hb' : l+p.h<p.b := by have h := r_plus_q p; omega
  let j : Fin p.n := ⟨l+p.h,hb'.trans (b_lt p)⟩
  have h := congrArg (fun a : J => coeff k p.n a j) hb
  change coeff k p.n (τ^(l+p.h)) j=coeff k p.n (τ^p.b*(cy*v.2*g)) j at h
  rw [coeff_tpow,if_pos rfl,coeff_shift,if_neg (Nat.not_le_of_gt hb')] at h
  exact one_ne_zero h

theorem full_criterion (cx cy : J) (l : ℕ) :
    kills (τ^l) (mapOnScaleTor k p cx cy ζ 1) ↔
      p.r≤l ∧ τ^p.e ∣ τ^(l-p.r)*(cx*cy-ζ^p.m) := by
  by_cases hl : p.r≤l
  · nth_rewrite 1 [← Nat.add_sub_of_le hl]
    rw [shift_iff]
    simp [hl]
  · exact ⟨fun h => (not_killed_below k p w cx cy l (Nat.lt_of_not_ge hl) h).elim,
      fun h => (hl h.1).elim⟩

#print axioms not_killed_below
#print axioms full_criterion
end AToricWThreshold419
