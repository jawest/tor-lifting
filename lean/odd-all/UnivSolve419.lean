import UnivArc419
noncomputable section
namespace OddAll419
open Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 800000
variable {R : Type} [CommRing R]


variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

local notation "P" => Polynomial k
local notation "s₀" => (Polynomial.X : Polynomial k)
local notation "ρ" => jetMk k N



variable {u L Q i : ℕ} {x y z : AToricJetSpecialize419.D k N}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "R₀" => rep k N

theorem solve_pivot {X : Polynomial k} (Y W : PowerSeries k)
    (hu : u<N) (ox : ordEq (ρ X) (τ^u)) (d : T^(N+u) ∣ (X : PowerSeries k)*Y-W) :
    ∃ V : PowerSeries k, T^N ∣ V-Y ∧ (X : PowerSeries k)*V=W := by
  obtain ⟨U,e,c⟩ := extract k N hu ox
  have unit : IsUnit (U : PowerSeries k) := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    change PowerSeries.constantCoeff k (U : PowerSeries k) ≠0
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe]
    exact c
  obtain ⟨R,hr⟩ := unit.exists_right_inv
  obtain ⟨D,h⟩ := d
  have ex : (X : PowerSeries k)=T^u*(U : PowerSeries k) := by
    rw [e,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
  refine ⟨Y-T^N*(R*D),⟨-(R*D),by ring⟩,?_⟩
  rw [ex] 
  rw [ex,pow_add] at h
  linear_combination h - T^N*T^u*D*hr

theorem solve (ho : outer k N u x y)
    (d : s₀^(N+u) ∣ R₀ x*R₀ y-R₀ z^(2*i+1)) : arc k N i x y z := by
  rw [←dvd_series,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_pow] at d
  by_cases hu : u<N
  · rcases ho.2.2.2 with ox|oy
    · obtain ⟨V,hv,e⟩ := solve_pivot k N _ _ hu (X:=R₀ x) (by rw [rep_spec];exact ox) d
      exact ⟨R₀ x,V,R₀ z,by rw [sub_self];exact dvd_zero _,hv,by rw [sub_self];exact dvd_zero _,e⟩
    · rw [mul_comm (R₀ x : PowerSeries k)] at d
      obtain ⟨V,hv,e⟩ := solve_pivot k N _ _ hu (X:=R₀ y) (by rw [rep_spec];exact oy) d
      exact ⟨V,R₀ y,R₀ z,hv,by rw [sub_self];exact dvd_zero _,by rw [sub_self];exact dvd_zero _,
        (mul_comm _ _).trans e⟩
  have un : u=N := le_antisymm ho.1 (le_of_not_gt hu)
  subst u
  have gone (w : J) (hw : τ^N ∣ w) : T^N ∣ (R₀ w : PowerSeries k) := by
    rw [dvd_series,low_div k N le_rfl,rep_spec]
    exact hw
  have dx := gone x ho.2.1
  have dy := gone y ho.2.2.1
  rw [pow_add] at d
  have dz := (dvd_sub_right (mul_dvd_mul dx dy)).mp d
  obtain ⟨R,h⟩ := dz
  exact ⟨T^N,T^N*R,R₀ z,dvd_sub (dvd_refl _) dx,
    dvd_sub (dvd_mul_right _ _) dy,by rw [sub_self];exact dvd_zero _,by rw [h,mul_assoc]⟩
end OddAll419
