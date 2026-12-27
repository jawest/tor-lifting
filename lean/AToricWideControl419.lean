import AToricWideH1419
import AToricScalarTor419
import Mathlib.RingTheory.PowerSeries.Basic

namespace AToricWideControl419
open AToricWideH1419 AToricScalarTor419 AToricJetSpecialize419 AToricHomologyTest419 AToricScalar419
universe u
variable (k : Type u) [Field k]
local notation "J" => AToricJetSpecialize419.D k 6
local notation "τ" => t k 6
local notation "T" => (PowerSeries.X : PowerSeries k)

/-- On the length-six A₂ jet (t³,t³+t⁴,t²), multiplication by t
kills the actual first Tor arrow even though the jet has no formal arc. -/
theorem killed_by_t : kills τ (mapOnScaleTor k 1) := by
  have hh : kills (τ^1) (mapOnScaleTor k 1) := by
    rw [intrinsic]
    apply (kills_coordinates (F1 k) (τ^1) (ciso (jetWide k))
      (ciso (jetWide k)) (ciso (jetWide k)) (ciso (jetWide k))
      (A k) (B k) (W k) (wireS k) (wireT k) (wireW k)).mpr
    intro v hv
    have h2 := congrArg Prod.snd hv
    change τ^3*v.1+τ^2*v.2=0 at h2
    have ht2 : τ^2*(v.2+τ*v.1)=0 := by linear_combination h2
    -- This direct annihilator uses the length-six quotient, independent of the
    -- earlier balanced-stratum Bounds.
    obtain ⟨repV,hrepV⟩ := Ideal.Quotient.mk_surjective (v.2+τ*v.1)
    change jetMk k 6 repV=v.2+τ*v.1 at hrepV
    rw [←hrepV,t,←map_pow,←map_mul] at ht2
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht2)
    have hz' : repV=(Polynomial.X : Polynomial k)^4*z := by
      apply mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial k)≠0))
      rw [hz,←mul_assoc,←pow_add]
    let w : J := jetMk k 6 z
    have hw : v.2 = -τ*v.1+τ^4*w := by
      rw [hz',map_mul,map_pow] at hrepV
      change τ^4*w=v.2+τ*v.1 at hrepV
      linear_combination -hrepV
    have h1 := congrArg Prod.fst hv
    change (-τ^4)*v.1+(-((1+τ)*τ^3))*v.2=0 at h1
    rw [hw] at h1
    have h7 := t_power_zero k (by decide : 6≤7)
    have h5 : τ^5*v.1=0 := by linear_combination h1+(1+τ)*w*h7
    obtain ⟨repU,hrepU⟩ := Ideal.Quotient.mk_surjective v.1
    change jetMk k 6 repU=v.1 at hrepU
    rw [←hrepU,t,←map_pow,←map_mul] at h5
    obtain ⟨z',hz₁⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h5)
    have hz₁' : repU=Polynomial.X*z' := by
      apply mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial k)≠0))
      rw [hz₁,←mul_assoc,←pow_succ]
    let u : J := jetMk k 6 z'
    have hu : v.1=τ*u := by
      rw [hz₁',map_mul] at hrepU
      exact hrepU.symm
    refine ⟨(u,-(τ^3*w)),Prod.ext ?_ ?_⟩
    · change τ^4*u+((1+τ)*τ^3)*(-(τ^3*w))=τ^1*(τ^2*v.1+0*v.2)
      rw [hu]
      linear_combination -(1+τ)*w*t_nil k 6
    · change (-τ^3)*u+(-τ^2)*(-(τ^3*w))=τ^1*(0*v.1+1*v.2)
      rw [hw,hu]
      ring
  simpa only [pow_one] using hh

theorem no_formal_arc :
    ¬ ∃ x y z : PowerSeries k, T^6 ∣ x-T^3 ∧
      T^6 ∣ y-T^3*(1+T) ∧ T^6 ∣ z-T^2 ∧ x*y=z^3 := by
  rintro ⟨x,y,z,⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩,h⟩
  have hx : x=T^3+T^6*u := by linear_combination hu
  have hy : y=T^3*(1+T)+T^6*v := by linear_combination hv
  have hz : z=T^2+T^6*w := by linear_combination hw
  have hp : x*y-z^3=T^7+T^9*(v+u*(1+T)+T^3*u*v-3*T*w-3*T^5*w^2-T^9*w^3) := by
    rw [hx,hy,hz]
    ring
  have hc := congrArg (PowerSeries.coeff k 7) hp
  rw [h,sub_self,map_zero,map_add,PowerSeries.coeff_X_pow,if_pos rfl,
    PowerSeries.coeff_X_pow_mul',if_neg (by decide : ¬(9:ℕ)≤7),add_zero] at hc
  exact zero_ne_one hc


theorem not_zero_arrow : ¬ kills (1 : J) (mapOnScaleTor k 1) := by
  intro h
  have hq : kills (τ^0) (mapOnScaleTor k 1) := by simpa only [pow_zero] using h
  have hh := (intrinsic k 0).mp hq
  have hs := (kills_coordinates (F1 k) (τ^0) (ciso (jetWide k))
    (ciso (jetWide k)) (ciso (jetWide k)) (ciso (jetWide k))
    (A k) (B k) (W k) (wireS k) (wireT k) (wireW k)).mp hh
  have hcy : A k (τ,-τ^2)=0 := by
    apply Prod.ext
    · change (-τ^4)*τ+(-((1+τ)*τ^3))*(-τ^2)=0
      linear_combination t_nil k 6
    · change τ^3*τ+τ^2*(-τ^2)=0
      ring
  obtain ⟨v,hv⟩ := hs (τ,-τ^2) hcy
  have hf := congrArg Prod.fst hv
  have hg := congrArg Prod.snd hv
  change τ^4*v.1+((1+τ)*τ^3)*v.2=τ^0*(τ^2*τ+0*(-τ^2)) at hf
  change (-τ^3)*v.1+(-τ^2)*v.2=τ^0*(0*τ+1*(-τ^2)) at hg
  have h5 : τ^5*v.1=τ^4 := by linear_combination -hf-(1+τ)*τ*hg
  let j : Fin 6 := ⟨4,by decide⟩
  have hc := congrArg (fun u : J => AToricJetSpecialize419.coeff k 6 u j) h5
  change AToricJetSpecialize419.coeff k 6 (τ^5*v.1) j =
    AToricJetSpecialize419.coeff k 6 (τ^4) j at hc
  rw [coeff_shift,if_neg (by decide : ¬(5≤j.val)),coeff_tpow,if_pos rfl] at hc
  exact zero_ne_one hc

#print axioms not_zero_arrow
#print axioms killed_by_t
#print axioms no_formal_arc
end AToricWideControl419
