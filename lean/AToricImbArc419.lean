import AToricWDepth419
import AToricImbTor419

namespace AToricImbArc419
open PowerSeries AToricSymTests419 AToricJetSpecialize419 AToricHomologyTest419
open AToricImbH1419 AToricImbTor419
universe u
variable (k : Type u) [Field k] (p : Bounds) (l : ℕ) (hl : l≤p.e)
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "τ" => t k p.n
local notation "J" => AToricSymTests419.J p k
local notation "d₀" => p.e-l

def exactJet (u v w : PowerSeries k) : Prop :=
  ∃ x y z : PowerSeries k, T^p.n ∣ x-T^(p.b+l)*u ∧
    T^p.n ∣ y-T^(p.b-l)*v ∧ T^p.n ∣ z-T^p.q*w ∧ x*y=z^p.m

def finiteJet (u v w : PowerSeries k) (M : ℕ) : Prop :=
  ∃ x y z : PowerSeries k, T^p.n ∣ x-T^(p.b+l)*u ∧
    T^p.n ∣ y-T^(p.b-l)*v ∧ T^p.n ∣ z-T^p.q*w ∧ T^M ∣ x*y-z^p.m

private theorem factor (u x : PowerSeries k) (b d : ℕ) (hbd : b+d≤p.n)
    (h : T^p.n ∣ x-T^b*u) :
    ∃ q : PowerSeries k, x=T^b*(u+T^d*q) := by
  obtain ⟨q,hq⟩ := h
  have ht : T^b*T^d*T^(p.n-(b+d))=T^p.n := by
    rw [←pow_add,←pow_add,Nat.add_sub_of_le hbd]
  refine ⟨T^(p.n-(b+d))*q,?_⟩
  linear_combination hq-q*ht

include hl in
theorem residual (u v w x y z : PowerSeries k)
    (hx : T^p.n ∣ x-T^(p.b+l)*u)
    (hy : T^p.n ∣ y-T^(p.b-l)*v)
    (hz : T^p.n ∣ z-T^p.q*w) :
    ∃ r : PowerSeries k, x*y-z^p.m=T^(2*p.b)*((u*v-w^p.m)+T^d₀*r) := by
  have hx₀ : p.b+l+d₀≤p.n := by unfold Bounds.n; omega
  have hy₀ : p.b-l+d₀≤p.n := by unfold Bounds.n; omega
  obtain ⟨a,ha⟩ := factor k p u x (p.b+l) d₀ hx₀ hx
  obtain ⟨b,hb⟩ := factor k p v y (p.b-l) d₀ hy₀ hy
  obtain ⟨c,hc⟩ := AToricWFormal419.factorZ k p w z hz
  have hc' : T^d₀*T^l=T^p.e := by rw [←pow_add,Nat.sub_add_cancel hl]
  have hPow : T^(p.b+l)*T^(p.b-l)=T^(2*p.b) := by
    rw [←pow_add,AToricImbJets419.exp_balanced p l hl]
  refine ⟨a*v+u*b+T^d₀*a*b-T^l*c,?_⟩
  rw [ha,hb,hc]
  linear_combination (u+T^d₀*a)*(v+T^d₀*b)*hPow+T^(2*p.b)*c*hc'

include hl in
theorem exact_criterion (u v w : PowerSeries k) (hunit : IsUnit v) :
    exactJet k p l u v w ↔ T^d₀ ∣ u*v-w^p.m := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    obtain ⟨r,hr⟩ := residual k p l hl u v w x y z hx hy hz
    rw [h,sub_self] at hr
    have hs := mul_eq_zero.mp hr.symm
    have hs' := hs.resolve_left (pow_ne_zero _ (PowerSeries.X_ne_zero : T≠0))
    refine ⟨-r,?_⟩
    linear_combination hs'
  · rintro ⟨r,hr⟩
    obtain ⟨V,hV⟩ := hunit
    have hi : v*(↑(V⁻¹) : PowerSeries k)=1 := by rw [←hV]; exact Units.mul_inv _
    have hx : T^(p.b+l)*T^d₀=T^p.n := by
      rw [←pow_add]; congr 1; unfold Bounds.n; omega
    have hPow : T^(p.b+l)*T^(p.b-l)=T^(2*p.b) := by
      rw [←pow_add,AToricImbJets419.exp_balanced p l hl]
    refine ⟨T^(p.b+l)*(↑(V⁻¹)*w^p.m),T^(p.b-l)*v,T^p.q*w,?_,?_,?_,?_⟩
    · refine ⟨-(↑(V⁻¹) : PowerSeries k)*r,?_⟩
      linear_combination -(↑(V⁻¹) : PowerSeries k)*T^(p.b+l)*hr+
        T^(p.b+l)*u*hi-(↑(V⁻¹) : PowerSeries k)*r*hx
    · simp
    · simp
    · rw [mul_pow,←pow_mul,q_times_m]
      linear_combination T^(2*p.b)*w^p.m*hi+v*(↑(V⁻¹) : PowerSeries k)*w^p.m*hPow

include hl in
theorem finite_criterion (u v w : PowerSeries k) (hunit : IsUnit v) (M : ℕ) :
    finiteJet k p l u v w M ↔ T^(min d₀ (M-2*p.b)) ∣ u*v-w^p.m := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    obtain ⟨r,hr⟩ := residual k p l hl u v w x y z hx hy hz
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    have he : i<d₀ := hi.trans_le (min_le_left _ _)
    have hM : i+2*p.b<M := by
      have h0 := hi.trans_le (min_le_right d₀ (M-2*p.b))
      omega
    have ht := PowerSeries.X_pow_dvd_iff.mp h (2*p.b+i) (by omega)
    rw [hr,coeff_X_pow_mul',if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      map_add,coeff_X_pow_mul',if_neg (Nat.not_le_of_gt he),add_zero] at ht
    exact ht
  · intro h
    by_cases he : d₀≤M-2*p.b
    · rw [min_eq_left he] at h
      obtain ⟨x,y,z,hx,hy,hz,heq⟩ := (exact_criterion k p l hl u v w hunit).mpr h
      refine ⟨x,y,z,hx,hy,hz,?_⟩
      rw [heq,sub_self]
      exact dvd_zero _
    · have hm : M-2*p.b≤d₀ := (Nat.lt_of_not_ge he).le
      rw [min_eq_right hm] at h
      obtain ⟨r,hr⟩ := h
      refine ⟨T^(p.b+l)*u,T^(p.b-l)*v,T^p.q*w,?_,?_,?_,?_⟩
      · simp
      · simp
      · simp
      · have hPow : T^(p.b+l)*T^(p.b-l)=T^(2*p.b) := by
          rw [←pow_add,AToricImbJets419.exp_balanced p l hl]
        have h0 : (T^(p.b+l)*u)*(T^(p.b-l)*v)-(T^p.q*w)^p.m =
            T^(2*p.b)*(u*v-w^p.m) := by
          rw [mul_pow,←pow_mul,q_times_m]
          linear_combination u*v*hPow
        rw [h0,hr,←mul_assoc,←pow_add]
        exact dvd_mul_of_dvd_left (pow_dvd_pow T (by omega)) _

theorem divisibility_iff_tor (u v w : Polynomial k) (hW : w.coeff 0≠0) (d : ℕ) (hd : d≤d₀) :
    T^d ∣ (u : PowerSeries k)*(v : PowerSeries k)-(w : PowerSeries k)^p.m ↔
      kills (τ^(p.r+(p.e-d)))
        (mapOnScaleTor k p l hl (jetMk k p.n u) (jetMk k p.n v) (jetMk k p.n w) 1) := by
  let i := p.e-d
  have hdi : i+d=p.e := Nat.sub_add_cancel (by omega)
  have hi : l ≤ i := by dsimp [i]; omega
  obtain ⟨W,hunit⟩ := AToricWFormal419.jetUnit k p w hW
  rw [← hunit,shift_iff k p l hl W _ _ i hi,hunit]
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
  rw [← hfj,← AToricWDepth419.jetProjection, hf]
  rw [← hdi,pow_add]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [ha,mul_assoc]⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [mul_assoc] at ha
    exact mul_left_cancel₀ (pow_ne_zero _ (PowerSeries.X_ne_zero : T≠0)) ha

theorem finite_iff_tor (u v w : Polynomial k) (hV : v.coeff 0≠0) (hW : w.coeff 0≠0) (M : ℕ) :
    finiteJet k p l (u : PowerSeries k) (v : PowerSeries k) (w : PowerSeries k) M ↔
      kills (τ^(p.r+(p.e-min d₀ (M-2*p.b))))
        (mapOnScaleTor k p l hl (jetMk k p.n u) (jetMk k p.n v) (jetMk k p.n w) 1) := by
  have hv' : IsUnit (v : PowerSeries k) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hV)
  exact (finite_criterion k p l hl _ _ _ hv' M).trans
    (divisibility_iff_tor k p l hl u v w hW _ (min_le_left _ _))

theorem arc_iff_tor (u v w : Polynomial k) (hV : v.coeff 0≠0) (hW : w.coeff 0≠0) :
    exactJet k p l (u : PowerSeries k) (v : PowerSeries k) (w : PowerSeries k) ↔
      kills (τ^(p.r+l))
        (mapOnScaleTor k p l hl (jetMk k p.n u) (jetMk k p.n v) (jetMk k p.n w) 1) := by
  have hv' : IsUnit (v : PowerSeries k) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hV)
  rw [exact_criterion k p l hl _ _ _ hv',divisibility_iff_tor k p l hl u v w hW d₀ le_rfl]
  have h : p.e-(p.e-l)=l := by omega
  rw [h]

#print axioms residual
#print axioms exact_criterion
#print axioms finite_criterion
#print axioms divisibility_iff_tor
#print axioms finite_iff_tor
#print axioms arc_iff_tor
end AToricImbArc419
