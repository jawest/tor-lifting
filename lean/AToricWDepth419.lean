import AToricWFormal419

namespace AToricWDepth419
open PowerSeries AToricSymTests419 AToricJetSpecialize419 AToricHomologyTest419
open AToricWH1419 AToricWTor419 AToricWFormal419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "τ" => t k p.n
local notation "J" => AToricSymTests419.J p k

def finiteUnitJet (u v w : PowerSeries k) (M : ℕ) : Prop :=
  ∃ x y z : PowerSeries k, T^p.n ∣ x-T^p.b*u ∧
    T^p.n ∣ y-T^p.b*v ∧ T^p.n ∣ z-T^p.q*w ∧ T^M ∣ x*y-z^p.m

theorem finite_criterion (u v w : PowerSeries k) (hw : IsUnit (constantCoeff k w)) (M : ℕ) :
    finiteUnitJet k p u v w M ↔ T^(min p.e (M-2*p.b)) ∣ u*v-w^p.m := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    obtain ⟨a,ha⟩ := factor k p u x hx
    obtain ⟨b,hb⟩ := factor k p v y hy
    obtain ⟨c,hc⟩ := factorZ k p w z hz
    have h' : x*y-z^p.m =
        T^(2*p.b)*((u*v-w^p.m)+T^p.e*(a*v+u*b+T^p.e*a*b-c)) := by
      rw [ha,hb,hc,two_mul,pow_add]
      ring
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    have he : i<p.e := hi.trans_le (min_le_left _ _)
    have hM : i+2*p.b<M := by
      have h0 := hi.trans_le (min_le_right p.e (M-2*p.b))
      omega
    have ht := PowerSeries.X_pow_dvd_iff.mp h (2*p.b+i) (by omega)
    rw [h',coeff_X_pow_mul',if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      map_add,coeff_X_pow_mul',if_neg (Nat.not_le_of_gt he),add_zero] at ht
    exact ht
  · intro h
    by_cases he : p.e≤M-2*p.b
    · rw [min_eq_left he] at h
      obtain ⟨x,y,z,hx,hy,hz,heq⟩ := (product_criterion k p u v w hw).mpr h
      refine ⟨x,y,z,hx,hy,hz,?_⟩
      rw [heq,sub_self]
      exact dvd_zero _
    · have hm : M-2*p.b≤p.e := (Nat.lt_of_not_ge he).le
      rw [min_eq_right hm] at h
      obtain ⟨r,hr⟩ := h
      refine ⟨T^p.b*u,T^p.b*v,T^p.q*w,?_,?_,?_,?_⟩
      · simp
      · simp
      · simp
      · have h0 : (T^p.b*u)*(T^p.b*v)-(T^p.q*w)^p.m =
          T^(2*p.b)*(u*v-w^p.m) := by
          rw [mul_pow,←pow_mul,q_times_m,two_mul,pow_add]
          ring
        rw [h0,hr,←mul_assoc,←pow_add]
        exact dvd_mul_of_dvd_left (pow_dvd_pow T (by omega)) _

theorem jetProjection (f : Polynomial k) :
    T^p.e ∣ (f : PowerSeries k) ↔ τ^p.e ∣ jetMk k p.n f := by
  have hep : p.e≤p.n := by unfold Bounds.n; omega
  have hpoly : T^p.e ∣ (f : PowerSeries k) ↔
      (Polynomial.X : Polynomial k)^p.e ∣ f := by
    rw [PowerSeries.X_pow_dvd_iff,Polynomial.X_pow_dvd_iff]
    simp only [Polynomial.coeff_coe]
  rw [hpoly]
  constructor
  · intro h
    simpa only [map_pow] using map_dvd (jetMk k p.n) h
  · rintro ⟨r,hr⟩
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    let j : Fin p.n := ⟨i,hi.trans_le hep⟩
    have hc := congrArg (fun s : J => AToricJetSpecialize419.coeff k p.n s j) hr
    change AToricJetSpecialize419.coeff k p.n (jetMk k p.n f) j =
      AToricJetSpecialize419.coeff k p.n (τ^p.e*r) j at hc
    rw [AToricJetSpecialize419.coeff_mk,coeff_shift,if_neg (Nat.not_le_of_gt hi)] at hc
    exact hc

theorem finite_iff_tor (u v w : Polynomial k) (hW : w.coeff 0≠0) (M : ℕ) :
    finiteUnitJet k p (u : PowerSeries k) (v : PowerSeries k) (w : PowerSeries k) M ↔
      kills (τ^(p.r+(p.e-min p.e (M-2*p.b))))
        (mapOnScaleTor k p (jetMk k p.n u) (jetMk k p.n v) (jetMk k p.n w) 1) := by
  let d := min p.e (M-2*p.b)
  let i := p.e-d
  have hd : d≤p.e := min_le_left _ _
  have hdi : i+d=p.e := Nat.sub_add_cancel hd
  have hW' : IsUnit (constantCoeff k (w : PowerSeries k)) := by
    rw [Polynomial.constantCoeff_coe]
    exact isUnit_iff_ne_zero.mpr hW
  rw [finite_criterion k p _ _ _ hW']
  obtain ⟨W,hunit⟩ := jetUnit k p w hW
  rw [← hunit,shift_iff]
  rw [hunit]
  let f := (Polynomial.X : Polynomial k)^i*(u*v-w^p.m)
  have hf : (f : PowerSeries k)=T^i*((u : PowerSeries k)*(v : PowerSeries k)-(w : PowerSeries k)^p.m) := by
    dsimp only [f]
    rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    apply congrArg ((T^i)*·)
    apply PowerSeries.ext
    intro n
    rw [Polynomial.coeff_coe,Polynomial.coeff_sub,map_sub,← Polynomial.coe_mul,
      ← Polynomial.coe_pow,Polynomial.coeff_coe,Polynomial.coeff_coe]
  have hfj : jetMk k p.n f=τ^i*(jetMk k p.n u*jetMk k p.n v-(jetMk k p.n w)^p.m) := by
    simp only [f,map_mul,map_pow,map_sub,t]
  change (T)^d ∣ (u : PowerSeries k)*(v : PowerSeries k)-(w : PowerSeries k)^p.m ↔
    (τ^p.e ∣ τ^i*(jetMk k p.n u*jetMk k p.n v-(jetMk k p.n w)^p.m))
  rw [← hfj,← jetProjection, hf]
  rw [← hdi,pow_add]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [ha,mul_assoc]⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [mul_assoc] at ha
    exact mul_left_cancel₀ (pow_ne_zero _ (PowerSeries.X_ne_zero : T≠0)) ha

#print axioms finite_criterion
#print axioms jetProjection
#print axioms finite_iff_tor
end AToricWDepth419
