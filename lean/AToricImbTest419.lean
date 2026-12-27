import AToricImbArc419
import AToricImbThreshold419

namespace AToricImbTest419
open PowerSeries AToricSymTests419 AToricJetSpecialize419 AToricHomologyTest419
open AToricImbH1419 AToricImbArc419 AToricImbThreshold419
universe u
variable (k : Type u) [Field k]

def p : Bounds := ⟨1,2,2,3,by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem shift_le : (1:ℕ)≤p.e := by decide
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n
local notation "T" => (PowerSeries.X : PowerSeries k)
noncomputable def w : Polynomial k := 1+Polynomial.X
local notation "w₀" => w k
local notation "w₁" => jetMk k p.n w₀

theorem w_unit : (w₀).coeff 0≠0 := by simp [w]

theorem finite_regression :
    exactJet k p 1 ((w₀^p.m : Polynomial k) : PowerSeries k) ((1 : Polynomial k) : PowerSeries k) (w₀ : PowerSeries k) ∧
    ¬exactJet k p 1 ((w₀^p.m+Polynomial.X : Polynomial k) : PowerSeries k) ((1 : Polynomial k) : PowerSeries k) (w₀ : PowerSeries k) ∧
    finiteJet k p 1 ((w₀^p.m+Polynomial.X : Polynomial k) : PowerSeries k) ((1 : Polynomial k) : PowerSeries k) (w₀ : PowerSeries k) 17 ∧
    ¬finiteJet k p 1 ((w₀^p.m+Polynomial.X : Polynomial k) : PowerSeries k) ((1 : Polynomial k) : PowerSeries k) (w₀ : PowerSeries k) 18 := by
  have h1 : IsUnit ((1 : Polynomial k) : PowerSeries k) := by rw [Polynomial.coe_one]; exact isUnit_one
  rw [exact_criterion k p 1 shift_le _ _ _ h1,exact_criterion k p 1 shift_le _ _ _ h1,
    finite_criterion k p 1 shift_le _ _ _ h1,finite_criterion k p 1 shift_le _ _ _ h1]
  simp only [Polynomial.coe_add,Polynomial.coe_pow,Polynomial.coe_X,Polynomial.coe_one,mul_one,sub_self,add_sub_cancel_left]
  change T^2 ∣ 0 ∧ ¬(T^2 ∣ T) ∧ T^1 ∣ T ∧ ¬(T^2 ∣ T)
  have hnot : ¬(T^2 ∣ T) := by
    intro h
    have hc := PowerSeries.X_pow_dvd_iff.mp h 1 (by decide)
    rw [PowerSeries.coeff_X] at hc
    simp at hc
  exact ⟨dvd_zero _,hnot,by rw [pow_one],hnot⟩

theorem tor_regression :
    ¬kills (1 : J) (mapOnScaleTor k p 1 shift_le (w₁^p.m) 1 w₁ 1) ∧
    kills τ (mapOnScaleTor k p 1 shift_le (w₁^p.m) 1 w₁ 1) ∧
    ¬kills τ (mapOnScaleTor k p 1 shift_le (w₁^p.m+τ) 1 w₁ 1) ∧
    kills (τ^2) (mapOnScaleTor k p 1 shift_le (w₁^p.m+τ) 1 w₁ 1) := by
  obtain ⟨W,hW⟩ := AToricWFormal419.jetUnit k p w₀ (w_unit k)
  refine ⟨?_,?_,?_,?_⟩
  · have hh := not_killed_below k p 1 shift_le W ((Units.val W)^p.m) 1 isUnit_one 0 (by decide)
    rw [hW] at hh
    simpa only [pow_zero] using hh
  · have hh := (arc_iff_tor k p 1 shift_le (w₀^p.m) 1 w₀ (by simp) (w_unit k)).mp (finite_regression k).1
    change kills (τ^1) _ at hh
    simpa only [pow_one,map_one,map_pow] using hh
  · intro h
    apply (finite_regression k).2.1
    apply (arc_iff_tor k p 1 shift_le (w₀^p.m+Polynomial.X) 1 w₀ (by simp) (w_unit k)).mpr
    change kills (τ^1) _
    simpa only [pow_one,map_add,map_pow,map_one,t] using h
  · have hh := (finite_iff_tor k p 1 shift_le (w₀^p.m+Polynomial.X) 1 w₀
      (by simp) (w_unit k) 17).mp (finite_regression k).2.2.1
    change kills (τ^2) _ at hh
    simpa only [map_add,map_pow,map_one,t] using hh

#print axioms finite_regression
#print axioms tor_regression
end AToricImbTest419
