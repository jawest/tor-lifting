import AToricPlateauShift419
import AToricPlateauActual419
import AToricPlateauVal419
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.RingTheory.MvPowerSeries.Inverse

namespace AToricWideFinite419
open PowerSeries AToricSymTests419 AToricJetSpecialize419 AToricHomologyTest419
open CategoryTheory AToricPlateauH1419 AToricPlateauActual419 AToricPlateauCriterion419
universe u
variable (k : Type u) [Field k] (p : Bounds) (e : ℕ) (he : 0<e) (heb : e≤p.b)
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "τ" => t k (p.b+e)
local notation "J" => AToricJetSpecialize419.D k (p.b+e)

def exactUnitJet (u v : PowerSeries k) : Prop :=
  ∃ x y z : PowerSeries k, T^(p.b+e) ∣ x-T^p.b*u ∧
    T^(p.b+e) ∣ y-T^p.b*v ∧ T^(p.b+e) ∣ z-T^p.q ∧ x*y=z^p.m

private theorem factor (u x : PowerSeries k) (h : T^(p.b+e) ∣ x-T^p.b*u) :
    ∃ w : PowerSeries k, x=T^p.b*(u+T^e*w) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,?_⟩
  change x-T^p.b*u=T^(p.b+e)*w at hw
  rw [pow_add] at hw
  linear_combination hw

private theorem factorZ (z : PowerSeries k) (h : T^(p.b+e) ∣ z-T^p.q) :
    ∃ w : PowerSeries k, z^p.m=T^(2*p.b)*(1+T^e*w) := by
  obtain ⟨w,hw⟩ := h
  have hq : p.q≤p.a := by
    unfold Bounds.a
    simpa using Nat.mul_le_mul_left p.q p.hj
  have hn : p.q≤p.b+e := by unfold Bounds.b; omega
  have heq : e≤(p.b+e)-p.q := by unfold Bounds.b; omega
  have ht : (T)^(p.b+e)=T^p.q*T^((p.b+e)-p.q) := by rw [← pow_add,Nat.add_sub_of_le hn]
  have hz : z=T^p.q*(1+T^((p.b+e)-p.q)*w) := by rw [ht] at hw; linear_combination hw
  have hd : (T)^e ∣ (1+T^((p.b+e)-p.q)*w)-1 := by
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow T heq) _
  obtain ⟨v,hv⟩ := hd.trans (sub_dvd_pow_sub_pow (1+T^((p.b+e)-p.q)*w) 1 p.m)
  rw [one_pow] at hv
  refine ⟨v,?_⟩
  rw [hz,mul_pow,←pow_mul,q_times_m]
  linear_combination T^(2*p.b)*hv

include he in
theorem product_criterion (u v : PowerSeries k) :
    exactUnitJet k p e u v ↔ T^e ∣ u*v-1 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    obtain ⟨a,ha⟩ := factor k p e u x hx
    obtain ⟨b,hb⟩ := factor k p e v y hy
    obtain ⟨c,hc⟩ := factorZ k p e z hz
    have h' : T^(2*p.b)*((u+T^e*a)*(v+T^e*b)) = T^(2*p.b)*(1+T^e*c) := by
      rw [ha,hb,hc] at h
      rw [two_mul,pow_add]
      linear_combination h
    have h'' := mul_left_cancel₀ (pow_ne_zero _ (PowerSeries.X_ne_zero : T≠0)) h'
    refine ⟨c-a*v-u*b-T^e*a*b,?_⟩
    linear_combination h''
  · rintro ⟨w,hw⟩
    have hc := congrArg (constantCoeff k) hw
    simp only [map_sub,map_mul,map_one,map_pow,constantCoeff_X,zero_pow (Nat.ne_of_gt he),zero_mul] at hc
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
        T^(p.b+e)*(-(↑(U⁻¹) : PowerSeries k)*w)
      rw [pow_add]
      linear_combination -(↑(U⁻¹) : PowerSeries k)*T^p.b*hw+T^p.b*v*hmul
    · simp
    · rw [← pow_mul,q_times_m,two_mul,pow_add]
      linear_combination (T^p.b)^2*hmul

theorem quotient_product_criterion (u v : Polynomial k) :
    (T)^e ∣ (u : PowerSeries k)*(v : PowerSeries k)-1 ↔
      τ^e ∣ jetMk k (p.b+e) u*jetMk k (p.b+e) v-1 := by
  have hep : e≤(p.b+e) := by omega
  have hpoly : (T)^e ∣ (u : PowerSeries k)*(v : PowerSeries k)-1 ↔
      (Polynomial.X : Polynomial k)^e ∣ u*v-1 := by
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
    simpa only [map_sub,map_mul,map_one,map_pow] using map_dvd (jetMk k (p.b+e)) h
  · rintro ⟨w,hw⟩
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    have hm : jetMk k (p.b+e) (u*v-1)=jetMk k (p.b+e) u*jetMk k (p.b+e) v-1 := by
      rw [map_sub,map_mul,map_one]
    let j : Fin (p.b+e) := ⟨i,hi.trans_le hep⟩
    rw [← hm] at hw
    have hc := congrArg (fun s : J => AToricJetSpecialize419.coeff k (p.b+e) s j) hw
    change AToricJetSpecialize419.coeff k (p.b+e) (jetMk k (p.b+e) (u*v-1)) j =
      AToricJetSpecialize419.coeff k (p.b+e) (τ^e*w) j at hc
    rw [AToricJetSpecialize419.coeff_mk,coeff_shift,if_neg (Nat.not_le_of_gt hi)] at hc
    exact hc


include he in
theorem arc_iff_combined (u v : Polynomial k) :
    exactUnitJet k p e (u : PowerSeries k) (v : PowerSeries k) ↔
      (¬kills (τ^(p.a-1)) (𝟙 (sourceTor k p e heb (jetMk k (p.b+e) u) (jetMk k (p.b+e) v))) ∧
      kills (τ^p.r) (mapOnScaleTor k p e heb (jetMk k (p.b+e) u) (jetMk k (p.b+e) v) 1)) := by
  rw [product_criterion k p e he,quotient_product_criterion]
  obtain ⟨β,hβ,C,hD⟩ := AToricPlateauVal419.power_normal_form k (p.b+e)
    (τ^(p.a+2*p.s)*(jetMk k (p.b+e) u*jetMk k (p.b+e) v-1))
  exact (combined_defect k p e heb _ _ β C hβ hD).symm

#print axioms product_criterion
#print axioms quotient_product_criterion
#print axioms arc_iff_combined

def finiteUnitJet (u v : PowerSeries k) (M : ℕ) : Prop :=
  ∃ x y z : PowerSeries k, T^(p.b+e) ∣ x-T^p.b*u ∧
    T^(p.b+e) ∣ y-T^p.b*v ∧ T^(p.b+e) ∣ z-T^p.q ∧ T^M ∣ x*y-z^p.m

theorem residual (u v x y z : PowerSeries k)
    (hx : T^(p.b+e) ∣ x-T^p.b*u)
    (hy : T^(p.b+e) ∣ y-T^p.b*v)
    (hz : T^(p.b+e) ∣ z-T^p.q) :
    ∃ c : PowerSeries k, x*y-z^p.m=T^(2*p.b)*((u*v-1)+T^e*c) := by
  obtain ⟨a,ha⟩ := factor k p e u x hx
  obtain ⟨b,hb⟩ := factor k p e v y hy
  obtain ⟨c,hc⟩ := factorZ k p e z hz
  have hPow : T^p.b*T^p.b=T^(2*p.b) := by rw [←pow_add,two_mul]
  refine ⟨a*v+u*b+T^e*a*b-c,?_⟩
  rw [ha,hb,hc]
  linear_combination (u+T^e*a)*(v+T^e*b)*hPow

include he in
theorem finite_criterion (u v : PowerSeries k) (M : ℕ) :
    finiteUnitJet k p e u v M ↔ T^(min e (M-2*p.b)) ∣ u*v-1 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    obtain ⟨r,hr⟩ := residual k p e u v x y z hx hy hz
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    have he' : i<e := hi.trans_le (min_le_left _ _)
    have hM : i+2*p.b<M := by
      have h0 := hi.trans_le (min_le_right e (M-2*p.b))
      omega
    have ht := PowerSeries.X_pow_dvd_iff.mp h (2*p.b+i) (by omega)
    rw [hr,coeff_X_pow_mul',if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      map_add,coeff_X_pow_mul',if_neg (Nat.not_le_of_gt he'),add_zero] at ht
    exact ht
  · intro h
    by_cases he' : e≤M-2*p.b
    · rw [min_eq_left he'] at h
      obtain ⟨x,y,z,hx,hy,hz,heq⟩ := (product_criterion k p e he u v).mpr h
      refine ⟨x,y,z,hx,hy,hz,?_⟩
      rw [heq,sub_self]
      exact dvd_zero _
    · rw [min_eq_right (by omega : M-2*p.b≤e)] at h
      obtain ⟨r,hr⟩ := h
      refine ⟨T^p.b*u,T^p.b*v,T^p.q,?_,?_,?_,?_⟩
      · simp
      · simp
      · simp
      · have h0 : (T^p.b*u)*(T^p.b*v)-(T^p.q)^p.m = T^(2*p.b)*(u*v-1) := by
          have hp : T^p.b*T^p.b=T^(2*p.b) := by rw [←pow_add,two_mul]
          rw [←pow_mul,q_times_m]
          linear_combination u*v*hp
        rw [h0,hr,←mul_assoc,←pow_add]
        exact dvd_mul_of_dvd_left (pow_dvd_pow T (by omega)) _

include he in
theorem finite_last_precision (u v : PowerSeries k) (M ν : ℕ) (hν : ν<e)
    (hd : T^ν ∣ u*v-1) (hnd : ¬T^(ν+1) ∣ u*v-1) :
    finiteUnitJet k p e u v M ↔ M≤2*p.b+ν := by
  rw [finite_criterion k p e he]
  constructor
  · intro h
    by_contra hm
    have hh : ν+1 ≤ min e (M-2*p.b) := le_min (by omega) (by omega)
    exact hnd ((pow_dvd_pow T hh).trans h)
  · intro h
    exact (pow_dvd_pow T ((min_le_right e (M-2*p.b)).trans (by omega))).trans hd

#print axioms residual
#print axioms finite_criterion
#print axioms finite_last_precision
theorem quotient_product_criterion_at (u v : Polynomial k) (d : ℕ) (hd : d≤p.b+e) :
    (T)^d ∣ (u : PowerSeries k)*(v : PowerSeries k)-1 ↔
      τ^d ∣ jetMk k (p.b+e) u*jetMk k (p.b+e) v-1 := by
  have hep : d≤(p.b+e) := hd
  have hpoly : (T)^d ∣ (u : PowerSeries k)*(v : PowerSeries k)-1 ↔
      (Polynomial.X : Polynomial k)^d ∣ u*v-1 := by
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
    simpa only [map_sub,map_mul,map_one,map_pow] using map_dvd (jetMk k (p.b+e)) h
  · rintro ⟨w,hw⟩
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    have hm : jetMk k (p.b+e) (u*v-1)=jetMk k (p.b+e) u*jetMk k (p.b+e) v-1 := by
      rw [map_sub,map_mul,map_one]
    let j : Fin (p.b+e) := ⟨i,hi.trans_le hep⟩
    rw [← hm] at hw
    have hc := congrArg (fun s : J => AToricJetSpecialize419.coeff k (p.b+e) s j) hw
    change AToricJetSpecialize419.coeff k (p.b+e) (jetMk k (p.b+e) (u*v-1)) j =
      AToricJetSpecialize419.coeff k (p.b+e) (τ^d*w) j at hc
    rw [AToricJetSpecialize419.coeff_mk,coeff_shift,if_neg (Nat.not_le_of_gt hi)] at hc
    exact hc


private theorem power_unit_dvd (a b : ℕ) (ha : a≤p.b+e) (C : Jˣ) :
    τ^a ∣ τ^b*(Units.val C) ↔ a≤b := by
  constructor
  · intro h
    have hc : τ^b*(Units.val C)*(Units.val (C⁻¹))=τ^b := by
      rw [mul_assoc,Units.mul_inv,mul_one]
    have hi : τ^a ∣ τ^b := by rw [←hc]; exact dvd_mul_of_dvd_left h _
    exact (AToricPlateauRing419.dvd_pow_iff k (p.b+e) a b ha).mp hi
  · intro h
    exact dvd_mul_of_dvd_left (pow_dvd_pow τ h) _

include he in
theorem finite_early (u v : Polynomial k) (M ν : ℕ) (C : Jˣ)
    (hΔ : jetMk k (p.b+e) u * jetMk k (p.b+e) v - 1 = τ^ν*(Units.val C))
    (hEarly : p.a+2*p.s+ν<p.b+e) :
    finiteUnitJet k p e (u : PowerSeries k) (v : PowerSeries k) M ↔
      M≤p.b+e ∨ ¬kills (τ^(M-(p.b+e)-1))
        (𝟙 (sourceTor k p e heb (jetMk k (p.b+e) u) (jetMk k (p.b+e) v))) := by
  have hb : p.b=p.a+p.s := rfl
  have hν : ν<e := by omega
  have hD : τ^(p.a+2*p.s)*(jetMk k (p.b+e) u*jetMk k (p.b+e) v-1)
      =τ^(p.a+2*p.s+ν)*(Units.val C) := by rw [hΔ,←mul_assoc,←pow_add]
  rw [finite_criterion k p e he,
    quotient_product_criterion_at k p e u v _ (by omega),hΔ,
    power_unit_dvd k p e _ _ (by omega) C,
    endpoint_threshold k p e heb _ _ _ C hEarly.le hD]
  by_cases hm : e≤M-2*p.b
  · rw [min_eq_left hm]
    omega
  · rw [min_eq_right (by omega : M-2*p.b≤e)]
    omega

include he in
theorem finite_plateau (u v : Polynomial k) (M : ℕ)
    (hD : τ^(p.a+2*p.s)*(jetMk k (p.b+e) u*jetMk k (p.b+e) v-1)=0) :
    finiteUnitJet k p e (u : PowerSeries k) (v : PowerSeries k) M ↔
      kills (τ^(p.r+(e-min e (M-2*p.b))))
        (mapOnScaleTor k p e heb (jetMk k (p.b+e) u) (jetMk k (p.b+e) v) 1) := by
  let d := min e (M-2*p.b)
  have hd : d≤e := min_le_left _ _
  have hP : p.b+(e-d)≤p.b+e := by omega
  rw [finite_criterion k p e he,
    quotient_product_criterion_at k p e u v _ (by omega),
    arrow_equiv]
  change _ ↔ arrowKilled k (p.b+e) p.a p.s _ _ (p.a-p.s+(e-d))
  have hh := AToricPlateauShift419.shift_on_plateau k (p.b+e) p.a p.s _ _ e (e-d) rfl (a_bound p) hD
  have ha := AToricPlateauRing419.ann k (p.b+e) (p.b+(e-d)) hP
    (jetMk k (p.b+e) u*jetMk k (p.b+e) v-1)
  rw [show p.b+e-(p.b+(e-d))=d by omega] at ha
  exact ha.symm.trans hh.symm

#print axioms quotient_product_criterion_at
#print axioms finite_early
#print axioms finite_plateau

include he in
theorem finite_by_tor_iff (u v : Polynomial k) (M : ℕ) :
    let U := jetMk k (p.b+e) u
    let V := jetMk k (p.b+e) v
    let E := sourceTor k p e heb U V
    let L := ¬kills (τ^(p.a-1)) (𝟙 E)
    finiteUnitJet k p e (u : PowerSeries k) (v : PowerSeries k) M ↔
      (L ∧ kills (τ^(p.r+(e-min e (M-2*p.b)))) (mapOnScaleTor k p e heb U V 1)) ∨
      (¬L ∧ (M≤p.b+e ∨ ¬kills (τ^(M-(p.b+e)-1)) (𝟙 E))) := by
  dsimp only
  let U := jetMk k (p.b+e) u
  let V := jetMk k (p.b+e) v
  obtain ⟨ν,hν,C,hΔ⟩ := AToricPlateauVal419.power_normal_form k (p.b+e) (U*V-1)
  have ha : 0<p.a := (Nat.mul_pos p.hd p.hg).trans_le (a_bound p)
  by_cases hh : p.a+2*p.s+ν<p.b+e
  · have hD : τ^(p.a+2*p.s)*(U*V-1)=τ^(p.a+2*p.s+ν)*(Units.val C) := by
      rw [hΔ,←mul_assoc,←pow_add]
    have hkill := (endpoint_threshold k p e heb U V _ C hh.le hD (p.a-1)).mpr (by omega)
    dsimp [U,V] at hkill
    simp only [hkill,not_true_eq_false,false_and,not_false_eq_true,true_and,false_or]
    exact finite_early k p e he heb u v M ν C hΔ hh
  · have hD : τ^(p.a+2*p.s)*(U*V-1)=0 := by
      rw [hΔ,←mul_assoc,←pow_add,AToricJetSpecialize419.t_power_zero k (by omega),zero_mul]
    have hD' : τ^(p.a+2*p.s)*(U*V-1)=τ^(p.b+e)*(Units.val (1 : Jˣ)) := by
      rw [hD,t_nil,zero_mul]
    have hkill : ¬kills (τ^(p.a-1)) (𝟙 (sourceTor k p e heb U V)) := by
      rw [endpoint_threshold k p e heb U V _ 1 (le_refl _) hD']
      omega
    dsimp [U,V] at hkill
    simpa [hkill] using finite_plateau k p e he heb u v M hD

#print axioms finite_by_tor_iff

include he in
theorem finite_by_exponents (u v : Polynomial k) (M l Q : ℕ)
    (hE : ∀ n : ℕ, kills (τ^n)
      (𝟙 (sourceTor k p e heb (jetMk k (p.b+e) u) (jetMk k (p.b+e) v))) ↔ l≤n)
    (hF : ∀ n : ℕ, kills (τ^n)
      (mapOnScaleTor k p e heb (jetMk k (p.b+e) u) (jetMk k (p.b+e) v) 1) ↔ Q≤n) :
    finiteUnitJet k p e (u : PowerSeries k) (v : PowerSeries k) M ↔
    if l<p.a then M≤p.b+e+l
    else if Q≤p.r then True else M≤p.b+e+2*p.a-Q := by
  have ha : 0<p.a := (Nat.mul_pos p.hd p.hg).trans_le (a_bound p)
  have h : ¬l≤p.a-1 ↔ ¬l<p.a := by omega
  have f (m : ℕ) := finite_by_tor_iff k p e he heb u v m
  dsimp only at f
  simp only [hE,hF,h,not_not] at f
  rw [f]
  by_cases hl : l<p.a
  · simp only [hl,if_true,not_true_eq_false,false_and,true_and,false_or]
    omega
  · have h0 : finiteUnitJet k p e (u : PowerSeries k) (v : PowerSeries k) 0 := by
      rw [finite_criterion k p e he]
      simp
    have hmax : Q≤p.r+e := by
      simpa [hl] using (f 0).mp h0
    simp only [hl,if_false,not_false_eq_true,true_and,false_and,or_false]
    by_cases hQ : Q≤p.r
    · rw [if_pos hQ]
      simp only [iff_true]
      exact hQ.trans (Nat.le_add_right _ _)
    · rw [if_neg hQ]
      have hb : p.b=p.a+p.s := rfl
      have hr : p.r=p.a-p.s := rfl
      have hs := a_bound p
      by_cases hm : e≤M-2*p.b
      · rw [min_eq_left hm]
        omega
      · rw [min_eq_right (by omega : M-2*p.b≤e)]
        omega

#print axioms finite_by_exponents

theorem kills_has_threshold {A B : ModuleCat J} (f : A ⟶ B) :
    ∃ l≤p.b+e, ∀ n : ℕ, kills (τ^n) f ↔ l≤n := by
  classical
  have hz : kills (τ^(p.b+e)) f := by
    rw [t_nil]
    intro x
    exact zero_smul J (f x)
  have h : ∃ i : ℕ, kills (τ^i) f := ⟨_,hz⟩
  refine ⟨Nat.find h,Nat.find_min' h hz,?_⟩
  intro n
  constructor
  · exact Nat.find_min' h
  · intro hn x
    have hs : τ^n=τ^(n-Nat.find h)*τ^(Nat.find h) := by
      rw [←pow_add,Nat.sub_add_cancel hn]
    rw [hs,mul_smul,Nat.find_spec h x,smul_zero]

include he in
theorem exact_tor_precision_profile (u v : Polynomial k) :
    let U := jetMk k (p.b+e) u
    let V := jetMk k (p.b+e) v
    let E := sourceTor k p e heb U V
    let F := mapOnScaleTor k p e heb U V 1
    ∃ l Q, Q≤l ∧ l≤p.a ∧
      (∀ n : ℕ, kills (τ^n) (𝟙 E) ↔ l≤n) ∧
      (∀ n : ℕ, kills (τ^n) F ↔ Q≤n) ∧
      (∀ M : ℕ, finiteUnitJet k p e (u : PowerSeries k) (v : PowerSeries k) M ↔
        if l<p.a then M≤p.b+e+l
        else if Q≤p.r then True else M≤p.b+e+2*p.a-Q) := by
  dsimp only
  let U := jetMk k (p.b+e) u
  let V := jetMk k (p.b+e) v
  obtain ⟨l,_,hE⟩ := kills_has_threshold k p e (𝟙 (sourceTor k p e heb U V))
  obtain ⟨Q,_,hF⟩ := kills_has_threshold k p e (mapOnScaleTor k p e heb U V 1)
  obtain ⟨β,hβ,C,hD⟩ := AToricPlateauVal419.power_normal_form k (p.b+e) (τ^(p.a+2*p.s)*(U*V-1))
  refine ⟨l,Q,?_,?_,hE,hF,fun M => finite_by_exponents k p e he heb u v M l Q hE hF⟩
  · apply (hF l).mp
    intro x
    have hx := (hE l).mpr le_rfl x
    have hx' : τ^l • x=0 := by simpa only [ModuleCat.id_apply] using hx
    rw [← map_smul, hx', map_zero]
  · apply (hE p.a).mp
    exact (endpoint_threshold k p e heb U V β C hβ hD p.a).mpr (Nat.sub_le ..)

#print axioms kills_has_threshold
#print axioms exact_tor_precision_profile
end AToricWideFinite419
