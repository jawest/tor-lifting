import AsymCutoff419
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

local notation "T" => (PowerSeries.X : PowerSeries k)

theorem dvd_series (d : Polynomial k) (n : ℕ) :
    T^n ∣ (d : PowerSeries k) ↔ Polynomial.X^n ∣ d := by
  rw [PowerSeries.X_pow_dvd_iff,Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_coe]

theorem jetker (a : Polynomial k) :
    jetMk k N a=0 ↔ (Polynomial.X)^N ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem ps_units (U V W : PowerSeries k) (m e : ℕ) (he : 0<e)
    (hw : PowerSeries.constantCoeff k W ≠0)
    (hd : T^e ∣ W^m-U*V) : IsUnit U ∧ IsUnit V := by
  obtain ⟨a,ha⟩ := hd
  have hc := congrArg (PowerSeries.constantCoeff k) ha
  simp only [map_sub,map_pow,map_mul,PowerSeries.constantCoeff_X,zero_pow he.ne',zero_mul] at hc
  have hn := pow_ne_zero m hw
  rw [sub_eq_zero.mp hc] at hn
  exact ⟨(MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr
    (left_ne_zero_of_mul hn)),(MvPowerSeries.isUnit_iff_constantCoeff).mpr
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hn))⟩

theorem ps_test {b₁ b₂ q m u w : ℕ} (U V W : Polynomial k)
    (bal : b₁+b₂=q*m) (hi : max b₁ b₂<N) (lo : u=min b₁ b₂)
    (qm : q≤max b₁ b₂) (hw : W.coeff 0≠0)
    (dw : ordEq ((jetMk k N W)^m-jetMk k N U*jetMk k N V) (τ^w)) :
    liftable T U V W b₁ b₂ q m N ↔ N+u≤b₁+b₂+w := by
  letI : IsDomain (PowerSeries k) := NoZeroDivisors.to_isDomain (MvPowerSeries Unit k)
  have hw' : PowerSeries.constantCoeff k (W : PowerSeries k) ≠0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe]
    exact hw
  rw [liftable_iff bal (Nat.add_sub_of_le hi.le) qm PowerSeries.X_ne_zero
    (ps_units k U V W m _ (by omega) hw')]
  have e := trunc_test k N (jetMk k N) rfl (jetker k N) Polynomial.X_ne_zero
    (d:=W^m-U*V) (w:=w) (by rw [map_sub,map_pow,map_mul];exact dw)
    (N-max b₁ b₂) (by omega)
  rw [←Polynomial.coe_pow,←Polynomial.coe_mul,←Polynomial.coe_sub,dvd_series,e]
  omega

end Asym419
