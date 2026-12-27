import AToricMixedFamily419
import Mathlib.RingTheory.MvPowerSeries.Inverse

namespace AToricMixedUnit419
open PowerSeries AToricSymTests419 AToricJetSpecialize419 AToricHomologyTest419
open AToricMixedH1419 AToricMixedTor419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "τ" => t k p.n
local notation "J" => AToricSymTests419.J p k

def exactUnitJet (u v : PowerSeries k) : Prop :=
  ∃ x y z : PowerSeries k, T^p.n ∣ x-T^p.b*u ∧
    T^p.n ∣ y-T^p.b*v ∧ T^p.n ∣ z-T^p.q ∧ x*y=z^p.m

private theorem factor (u x : PowerSeries k) (h : T^p.n ∣ x-T^p.b*u) :
    ∃ w : PowerSeries k, x=T^p.b*(u+T^p.e*w) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,?_⟩
  change x-T^p.b*u=T^(p.b+p.e)*w at hw
  rw [pow_add] at hw
  linear_combination hw

private theorem factorZ (z : PowerSeries k) (h : T^p.n ∣ z-T^p.q) :
    ∃ w : PowerSeries k, z^p.m=T^(2*p.b)*(1+T^p.e*w) := by
  obtain ⟨w,hw⟩ := h
  have hq : p.q≤p.a := by
    unfold Bounds.a
    simpa using Nat.mul_le_mul_left p.q p.hj
  have hn : p.q≤p.n := (q_lt p).le
  have he : p.e≤p.n-p.q := by unfold Bounds.n Bounds.b; omega
  have ht : (T)^p.n=T^p.q*T^(p.n-p.q) := by rw [← pow_add,Nat.add_sub_of_le hn]
  have hz : z=T^p.q*(1+T^(p.n-p.q)*w) := by rw [ht] at hw; linear_combination hw
  have hd : (T)^p.e ∣ (1+T^(p.n-p.q)*w)-1 := by
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow T he) _
  obtain ⟨v,hv⟩ := hd.trans (sub_dvd_pow_sub_pow (1+T^(p.n-p.q)*w) 1 p.m)
  rw [one_pow] at hv
  refine ⟨v,?_⟩
  rw [hz,mul_pow,←pow_mul,q_times_m]
  linear_combination T^(2*p.b)*hv

theorem product_criterion (u v : PowerSeries k) :
    exactUnitJet k p u v ↔ T^p.e ∣ u*v-1 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    obtain ⟨a,ha⟩ := factor k p u x hx
    obtain ⟨b,hb⟩ := factor k p v y hy
    obtain ⟨c,hc⟩ := factorZ k p z hz
    have h' : T^(2*p.b)*((u+T^p.e*a)*(v+T^p.e*b)) = T^(2*p.b)*(1+T^p.e*c) := by
      rw [ha,hb,hc] at h
      rw [two_mul,pow_add]
      linear_combination h
    have h'' := mul_left_cancel₀ (pow_ne_zero _ (PowerSeries.X_ne_zero : T≠0)) h'
    refine ⟨c-a*v-u*b-T^p.e*a*b,?_⟩
    linear_combination h''
  · rintro ⟨w,hw⟩
    have hc := congrArg (constantCoeff k) hw
    simp only [map_sub,map_mul,map_one,map_pow,constantCoeff_X,zero_pow (Nat.ne_of_gt p.he),zero_mul] at hc
    have hu : IsUnit (constantCoeff k u) := by
      apply isUnit_iff_ne_zero.mpr
      intro h
      rw [h,zero_mul,zero_sub,neg_eq_zero] at hc
      exact one_ne_zero hc
    have hu' : IsUnit u := (MvPowerSeries.isUnit_iff_constantCoeff).mpr hu
    obtain ⟨U,hU⟩ := hu'
    have hmul : u*(↑(U⁻¹) : PowerSeries k)=1 := by
      rw [← hU]
      exact Units.mul_inv _
    refine ⟨T^p.b*u,T^p.b*↑(U⁻¹),T^p.q,?_,?_,?_,?_⟩
    · simp
    · refine ⟨-(↑(U⁻¹) : PowerSeries k)*w,?_⟩
      change T^p.b*(↑(U⁻¹) : PowerSeries k)-T^p.b*v =
        T^(p.b+p.e)*(-(↑(U⁻¹) : PowerSeries k)*w)
      rw [pow_add]
      linear_combination -(↑(U⁻¹) : PowerSeries k)*T^p.b*hw+T^p.b*v*hmul
    · simp
    · rw [← pow_mul,q_times_m,two_mul,pow_add]
      linear_combination (T^p.b)^2*hmul

theorem quotient_product_criterion (u v : Polynomial k) :
    (T)^p.e ∣ (u : PowerSeries k)*(v : PowerSeries k)-1 ↔
      τ^p.e ∣ jetMk k p.n u*jetMk k p.n v-1 := by
  have hep : p.e≤p.n := by unfold Bounds.n; omega
  have hpoly : (T)^p.e ∣ (u : PowerSeries k)*(v : PowerSeries k)-1 ↔
      (Polynomial.X : Polynomial k)^p.e ∣ u*v-1 := by
    rw [PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
    have hcoeff (a : ℕ) :
        PowerSeries.coeff k a ((u : PowerSeries k)*(v : PowerSeries k)-1) = (u*v-1).coeff a := by
      rw [map_sub,Polynomial.coeff_sub,← Polynomial.coe_mul,Polynomial.coeff_coe,
        ← Polynomial.coe_one,Polynomial.coeff_coe]
    constructor <;> intro h a ha
    · exact (hcoeff a).symm.trans (h a ha)
    · exact (hcoeff a).trans (h a ha)
  rw [hpoly]
  constructor
  · intro h
    simpa only [map_sub,map_mul,map_one,map_pow] using map_dvd (jetMk k p.n) h
  · rintro ⟨w,hw⟩
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    have hm : jetMk k p.n (u*v-1)=jetMk k p.n u*jetMk k p.n v-1 := by
      rw [map_sub,map_mul,map_one]
    let j : Fin p.n := ⟨i,hi.trans_le hep⟩
    rw [← hm] at hw
    have hc := congrArg (fun s : J => AToricJetSpecialize419.coeff k p.n s j) hw
    change AToricJetSpecialize419.coeff k p.n (jetMk k p.n (u*v-1)) j =
      AToricJetSpecialize419.coeff k p.n (τ^p.e*w) j at hc
    rw [AToricJetSpecialize419.coeff_mk,coeff_shift,if_neg (Nat.not_le_of_gt hi)] at hc
    exact hc

theorem arc_iff_tor (u v : Polynomial k) :
    exactUnitJet k p (u : PowerSeries k) (v : PowerSeries k) ↔
      kills (τ^(p.r+0)) (mapOnScaleTor k p (jetMk k p.n u) (jetMk k p.n v) 1) := by
  rw [product_criterion,quotient_product_criterion,shift_iff,pow_zero,one_mul]

#print axioms product_criterion
#print axioms quotient_product_criterion
#print axioms arc_iff_tor
end AToricMixedUnit419
