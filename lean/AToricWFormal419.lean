import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.GeomSum
import AToricWTor419
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse

namespace AToricWFormal419
open PowerSeries AToricSymTests419 AToricJetSpecialize419 AToricHomologyTest419
open AToricWH1419 AToricWTor419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "τ" => t k p.n
local notation "J" => AToricSymTests419.J p k

def exactUnitJet (u v w : PowerSeries k) : Prop :=
  ∃ x y z : PowerSeries k, T^p.n ∣ x-T^p.b*u ∧
    T^p.n ∣ y-T^p.b*v ∧ T^p.n ∣ z-T^p.q*w ∧ x*y=z^p.m

theorem factor (u x : PowerSeries k) (h : T^p.n ∣ x-T^p.b*u) :
    ∃ w : PowerSeries k, x=T^p.b*(u+T^p.e*w) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,?_⟩
  change x-T^p.b*u=T^(p.b+p.e)*w at hw
  rw [pow_add] at hw
  linear_combination hw

theorem factorZ (w z : PowerSeries k) (h : T^p.n ∣ z-T^p.q*w) :
    ∃ q : PowerSeries k, z^p.m=T^(2*p.b)*(w^p.m+T^p.e*q) := by
  obtain ⟨q,hq₀⟩ := h
  have hq : p.q≤p.a := by
    unfold Bounds.a
    simpa using Nat.mul_le_mul_left p.q p.hj
  have hn : p.q≤p.n := (q_lt p).le
  have he : p.e≤p.n-p.q := by unfold Bounds.n Bounds.b; omega
  have ht : (T)^p.n=T^p.q*T^(p.n-p.q) := by rw [← pow_add,Nat.add_sub_of_le hn]
  have hz : z=T^p.q*(w+T^(p.n-p.q)*q) := by rw [ht] at hq₀; linear_combination hq₀
  have hd : (T)^p.e ∣ (w+T^(p.n-p.q)*q)-w := by
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow T he) _
  obtain ⟨v,hv⟩ := hd.trans (sub_dvd_pow_sub_pow (w+T^(p.n-p.q)*q) w p.m)
  refine ⟨v,?_⟩
  rw [hz,mul_pow,←pow_mul,q_times_m]
  linear_combination T^(2*p.b)*hv

theorem product_criterion (u v w : PowerSeries k) (hw₀ : IsUnit (constantCoeff k w)) :
    exactUnitJet k p u v w ↔ T^p.e ∣ u*v-w^p.m := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    obtain ⟨a,ha⟩ := factor k p u x hx
    obtain ⟨b,hb⟩ := factor k p v y hy
    obtain ⟨c,hc⟩ := factorZ k p w z hz
    have h' : T^(2*p.b)*((u+T^p.e*a)*(v+T^p.e*b)) = T^(2*p.b)*(w^p.m+T^p.e*c) := by
      rw [ha,hb,hc] at h
      rw [two_mul,pow_add]
      linear_combination h
    have h'' := mul_left_cancel₀ (pow_ne_zero _ (PowerSeries.X_ne_zero : T≠0)) h'
    refine ⟨c-a*v-u*b-T^p.e*a*b,?_⟩
    linear_combination h''
  · rintro ⟨r,hw⟩
    have hc := congrArg (constantCoeff k) hw
    simp only [map_sub,map_mul,map_one,map_pow,constantCoeff_X,zero_pow (Nat.ne_of_gt p.he),zero_mul] at hc
    have hu : IsUnit (constantCoeff k u) := by
      apply isUnit_iff_ne_zero.mpr
      intro h
      rw [h,zero_mul,zero_sub,neg_eq_zero] at hc
      exact pow_ne_zero _ hw₀.ne_zero hc
    have hu' : IsUnit u := (MvPowerSeries.isUnit_iff_constantCoeff).mpr hu
    obtain ⟨U,hU⟩ := hu'
    have hmul : u*(↑(U⁻¹) : PowerSeries k)=1 := by
      rw [← hU]
      exact Units.mul_inv _
    refine ⟨T^p.b*u,T^p.b*(↑(U⁻¹)*w^p.m),T^p.q*w,?_,?_,?_,?_⟩
    · simp
    · refine ⟨-(↑(U⁻¹) : PowerSeries k)*r,?_⟩
      change T^p.b*((↑(U⁻¹) : PowerSeries k)*w^p.m)-T^p.b*v =
        T^(p.b+p.e)*(-(↑(U⁻¹) : PowerSeries k)*r)
      rw [pow_add]
      linear_combination -(↑(U⁻¹) : PowerSeries k)*T^p.b*hw+T^p.b*v*hmul
    · simp
    · rw [mul_pow,← pow_mul,q_times_m,two_mul,pow_add]
      linear_combination (T^p.b)^2*w^p.m*hmul

theorem quotient_product_criterion (u v w : Polynomial k) :
    (T)^p.e ∣ (u : PowerSeries k)*(v : PowerSeries k)-(w : PowerSeries k)^p.m ↔
      τ^p.e ∣ jetMk k p.n u*jetMk k p.n v-(jetMk k p.n w)^p.m := by
  have hep : p.e≤p.n := by unfold Bounds.n; omega
  have hpoly : (T)^p.e ∣ (u : PowerSeries k)*(v : PowerSeries k)-(w : PowerSeries k)^p.m ↔
      (Polynomial.X : Polynomial k)^p.e ∣ u*v-w^p.m := by
    rw [PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
    have hcoeff (a : ℕ) :
        PowerSeries.coeff k a ((u : PowerSeries k)*(v : PowerSeries k)-(w : PowerSeries k)^p.m) = (u*v-w^p.m).coeff a := by
      rw [map_sub,Polynomial.coeff_sub,← Polynomial.coe_mul,Polynomial.coeff_coe,
        ← Polynomial.coe_pow,Polynomial.coeff_coe]
    constructor <;> intro h a ha
    · exact (hcoeff a).symm.trans (h a ha)
    · exact (hcoeff a).trans (h a ha)
  rw [hpoly]
  constructor
  · intro h
    simpa only [map_sub,map_mul,map_pow] using map_dvd (jetMk k p.n) h
  · rintro ⟨r,hw⟩
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    have hm : jetMk k p.n (u*v-w^p.m)=jetMk k p.n u*jetMk k p.n v-(jetMk k p.n w)^p.m := by
      rw [map_sub,map_mul,map_pow]
    let j : Fin p.n := ⟨i,hi.trans_le hep⟩
    rw [← hm] at hw
    have hc := congrArg (fun s : J => AToricJetSpecialize419.coeff k p.n s j) hw
    change AToricJetSpecialize419.coeff k p.n (jetMk k p.n (u*v-w^p.m)) j =
      AToricJetSpecialize419.coeff k p.n (τ^p.e*r) j at hc
    rw [AToricJetSpecialize419.coeff_mk,coeff_shift,if_neg (Nat.not_le_of_gt hi)] at hc
    exact hc


theorem jetUnit (w : Polynomial k) (hw : w.coeff 0≠0) :
    IsUnit (jetMk k p.n w) := by
  have h : (Polynomial.X : Polynomial k)^1 ∣ w-Polynomial.C (w.coeff 0) := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    have h0 : i=0 := by omega
    subst i
    simp
  rw [pow_one] at h
  obtain ⟨f,hf⟩ := h
  let c : k →+* J := (jetMk k p.n).comp Polynomial.C
  obtain ⟨a,ha⟩ := (isUnit_iff_ne_zero.mpr hw).map c
  let q : J := jetMk k p.n f
  have hj := congrArg (jetMk k p.n) hf
  simp only [map_sub,map_mul] at hj
  change jetMk k p.n w-c (w.coeff 0)=τ*q at hj
  let z : J := (↑(a⁻¹) : J)*τ*q
  have hn : IsNilpotent z := by
    refine ⟨p.n,?_⟩
    change ((↑(a⁻¹) : J)*τ*q)^p.n=0
    rw [mul_pow,mul_pow,t_nil,mul_zero,zero_mul]
  have hinv : (↑a : J)*(↑(a⁻¹) : J)=1 := Units.mul_inv a
  have he : jetMk k p.n w=(↑a : J)*(1+z) := by
    change jetMk k p.n w=(↑a : J)*(1+(↑(a⁻¹) : J)*τ*q)
    rw [← ha] at hj
    linear_combination hj-τ*q*hinv
  rw [he]
  exact a.isUnit.mul hn.isUnit_one_add

theorem arc_iff_tor (u v w : Polynomial k) (hw : w.coeff 0≠0) :
    exactUnitJet k p (u : PowerSeries k) (v : PowerSeries k) (w : PowerSeries k) ↔
      kills (τ^(p.r+0)) (mapOnScaleTor k p (jetMk k p.n u) (jetMk k p.n v) (jetMk k p.n w) 1) := by
  have hunit : IsUnit (constantCoeff k (w : PowerSeries k)) := by
    rw [Polynomial.constantCoeff_coe]
    exact isUnit_iff_ne_zero.mpr hw
  rw [product_criterion k p _ _ _ hunit,quotient_product_criterion]
  obtain ⟨z,hz⟩ := jetUnit k p w hw
  rw [← hz,shift_iff,pow_zero,one_mul]

#print axioms product_criterion
#print axioms quotient_product_criterion
#print axioms jetUnit
#print axioms arc_iff_tor
end AToricWFormal419
