import AToricWDepth419

namespace AToricWTest419
open PowerSeries AToricSymTests419 AToricJetSpecialize419 AToricHomologyTest419
open AToricWH1419 AToricWTor419 AToricWFormal419
universe u
variable (k : Type u) [Field k]
def p : Bounds := ⟨1,1,2,2,by decide,by decide,by decide,by decide,by decide,by decide⟩
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n
local notation "T" => (PowerSeries.X : PowerSeries k)
noncomputable def w : Polynomial k := 1+Polynomial.X
local notation "w₀" => w k
local notation "ζ" => jetMk k p.n w₀

theorem poly_unit : (w₀).coeff 0≠0 := by simp [w]

theorem visible_z_digit :
    AToricJetSpecialize419.coeff k p.n (τ^p.q*ζ) ⟨p.q+1,by decide⟩=1 := by
  have hw : ζ=1+τ := by simp [w,t]
  rw [hw,mul_add,mul_one,←pow_succ,coeff_add,coeff_tpow,coeff_tpow]
  simp

theorem two_lifts :
    exactUnitJet k p 1 ((w₀^p.m : Polynomial k) : PowerSeries k) (w₀ : PowerSeries k) ∧
    ¬exactUnitJet k p 1 ((w₀^p.m+Polynomial.X : Polynomial k) : PowerSeries k) (w₀ : PowerSeries k) := by
  have hl : IsUnit (constantCoeff k (w₀ : PowerSeries k)) := by
    rw [Polynomial.constantCoeff_coe]
    exact isUnit_iff_ne_zero.mpr (poly_unit k)
  constructor
  · rw [product_criterion k p _ _ _ hl,Polynomial.coe_pow,one_mul,sub_self]
    exact dvd_zero _
  · intro ha
    have h := (product_criterion k p _ _ _ hl).mp ha
    rw [Polynomial.coe_add,Polynomial.coe_pow,Polynomial.coe_X,one_mul,add_sub_cancel_left] at h
    have hh := PowerSeries.X_pow_dvd_iff.mp h 1 (by decide)
    rw [coeff_X] at hh
    simp at hh

theorem changed_tor_class :
    kills (τ^(p.r+0)) (mapOnScaleTor k p 1 (ζ^p.m) ζ 1) ∧
    ¬ kills (τ^(p.r+0)) (mapOnScaleTor k p 1 (ζ^p.m+τ) ζ 1) ∧
    kills (τ^(p.r+1)) (mapOnScaleTor k p 1 (ζ^p.m+τ) ζ 1) := by
  obtain ⟨W,hW⟩ := jetUnit k p w₀ (poly_unit k)
  rw [← hW,AToricWTor419.shift_iff k p W,AToricWTor419.shift_iff k p W,AToricWTor419.shift_iff k p W]
  simp only [one_mul,sub_self,mul_zero,pow_zero,add_sub_cancel_left,pow_one]
  refine ⟨dvd_zero _,?_,?_⟩
  · rintro ⟨v,hv⟩
    let i : Fin p.n := ⟨1,by decide⟩
    have hc := congrArg (fun q : J => AToricJetSpecialize419.coeff k p.n q i) hv
    have hcc : AToricJetSpecialize419.coeff k p.n (τ^1) i =
      AToricJetSpecialize419.coeff k p.n (τ^p.e*v) i := by simpa only [pow_one] using hc
    rw [coeff_tpow,if_pos rfl,coeff_shift,if_neg (by decide : ¬(p.e ≤ i.val))] at hcc
    exact one_ne_zero hcc
  · change τ^2 ∣ τ*τ
    rw [pow_two]


theorem last_finite_nonmonomial :
    AToricWDepth419.finiteUnitJet k p 1 ((w₀^p.m+Polynomial.X : Polynomial k) : PowerSeries k)
      (w₀ : PowerSeries k) 13 ∧
    ¬AToricWDepth419.finiteUnitJet k p 1 ((w₀^p.m+Polynomial.X : Polynomial k) : PowerSeries k)
      (w₀ : PowerSeries k) 14 := by
  have hw : IsUnit (constantCoeff k (w₀ : PowerSeries k)) := by
    rw [Polynomial.constantCoeff_coe]
    exact isUnit_iff_ne_zero.mpr (poly_unit k)
  rw [AToricWDepth419.finite_criterion k p _ _ _ hw,
    AToricWDepth419.finite_criterion k p _ _ _ hw]
  simp only [Polynomial.coe_add,Polynomial.coe_pow,Polynomial.coe_X,one_mul,add_sub_cancel_left]
  change T^1 ∣ T ∧ ¬(T^2 ∣ T)
  refine ⟨by rw [pow_one],?_⟩
  intro ht
  have h := PowerSeries.X_pow_dvd_iff.mp ht 1 (by decide)
  rw [coeff_X] at h
  simp at h

#print axioms last_finite_nonmonomial
#print axioms visible_z_digit
#print axioms two_lifts
#print axioms changed_tor_class
end AToricWTest419
