import AToricWideFinite419
import AToricPlateauTest419

namespace AToricWideFiniteTest419
open PowerSeries AToricPlateauTest419 AToricWideFinite419
universe u
variable (k : Type u) [Field k]
local notation "T" => (PowerSeries.X : PowerSeries k)

theorem two_last_precisions (M : ℕ) :
    (finiteUnitJet k p 3 (1 : PowerSeries k) (1+T) M ↔ M≤7) ∧
    (finiteUnitJet k p 3 (1 : PowerSeries k) (1+T^2) M ↔ M≤8) := by
  have noStep (i : ℕ) : ¬T^(i+1) ∣ T^i := by
    intro h
    have hh := (PowerSeries.X_pow_dvd_iff.mp h) i (by omega)
    rw [PowerSeries.coeff_X_pow] at hh
    simp at hh
  constructor
  · have h := finite_last_precision k p 3 (by decide) 1 (1+T) M 1 (by decide)
      (by simp) (by simpa using noStep 1)
    exact h
  · have h := finite_last_precision k p 3 (by decide) 1 (1+T^2) M 2 (by decide)
      (by simp) (by simpa using noStep 2)
    exact h

#print axioms two_last_precisions

open CategoryTheory AToricSymTests419 AToricJetSpecialize419 AToricHomologyTest419
open AToricPlateauActual419 AToricPlateauH1419
local notation "J" => AToricJetSpecialize419.D k (p.b+3)
local notation "τ" => t k (p.b+3)

theorem late_atom_has_same_source_but_changes_arrow :
    (∀ l, kills (τ^l) (𝟙 (sourceTor k p 3 e_le_b 1 (1+τ^2))) ↔ 2≤l) ∧
    ¬kills (τ^1) (mapOnScaleTor k p 3 e_le_b 1 (1+τ^2) 1) ∧
    kills (τ^2) (mapOnScaleTor k p 3 e_le_b 1 (1+τ^2) 1) := by
  have hD : τ^(p.a+2*p.s)*((1:J)*(1+τ^2)-1)=0 := by
    change τ^4*((1:J)*(1+τ^2)-1)=0
    calc _ = τ^6 := by ring
         _ = 0 := t_nil k (p.b+3)
  have hD' : τ^(p.a+2*p.s)*((1:J)*(1+τ^2)-1)=τ^6*(Units.val (1:Jˣ)) := by
    have hz : τ^6=0 := t_nil k (p.b+3)
    rw [hD,hz,zero_mul]
  refine ⟨fun l => endpoint_threshold k p 3 e_le_b 1 (1+τ^2) 6 1 (by decide) hD' l,?_,?_⟩
  · rw [arrow_equiv]
    change ¬AToricPlateauCriterion419.arrowKilled k (p.b+3) p.a p.s 1 (1+τ^2) (p.a-p.s+0)
    have hh := AToricPlateauShift419.shift_on_plateau k (p.b+3) p.a p.s 1 (1+τ^2) 3 0 rfl (by decide) hD
    intro hk
    have h0 := hh.mp hk
    have h : τ^(p.a+p.s+0)*((1:J)*(1+τ^2)-1)=τ^5 := by change τ^3*((1:J)*(1+τ^2)-1)=τ^5; ring
    rw [h] at h0
    have h6 : τ^6 ∣ τ^5 := by rw [h0]; exact dvd_zero _
    have := (AToricPlateauRing419.dvd_pow_iff k (p.b+3) 6 5 (by decide)).mp h6
    omega
  · rw [arrow_equiv]
    change AToricPlateauCriterion419.arrowKilled k (p.b+3) p.a p.s 1 (1+τ^2) (p.a-p.s+1)
    have hh := AToricPlateauShift419.shift_on_plateau k (p.b+3) p.a p.s 1 (1+τ^2) 3 1 rfl (by decide) hD
    apply hh.mpr
    change τ^4*((1:J)*(1+τ^2)-1)=0
    exact hD

#print axioms late_atom_has_same_source_but_changes_arrow
end AToricWideFiniteTest419
