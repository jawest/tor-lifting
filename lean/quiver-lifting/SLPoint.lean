import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring
open PowerSeries
namespace Slope
noncomputable section
variable {k : Type} [Field k] {a N : ℕ}
abbrev Point (k : Type) [Field k] := k⟦X⟧ × k⟦X⟧

def Close (N : ℕ) (x y : Point k) :=
  X^N ∣ x.1 - y.1 ∧ X^N ∣ x.2 - y.2

theorem Close.refl (N : ℕ) (x : Point k) : Close N x x := by simp [Close]
theorem Close.symm {x y : Point k} (h : Close N x y) : Close N y x :=
  ⟨by rw [←neg_sub];exact dvd_neg.mpr h.1,by rw [←neg_sub];exact dvd_neg.mpr h.2⟩
theorem Close.trans {x y z : Point k} (h : Close N x y) (g : Close N y z) : Close N x z :=
  ⟨by simpa using dvd_add h.1 g.1,by simpa using dvd_add h.2 g.2⟩

/-- false uses the first pivot. true is the chart at infinity,
with zero constant term in the other normalized coordinate. -/
structure Data (k : Type) [Field k] where
  a : ℕ
  tag : Bool
  u : k⟦X⟧
  unit : IsUnit u
  b : k⟦X⟧
  inf : tag = true → constantCoeff k b = 0

def vec (a : ℕ) (flag : Bool) (u b : k⟦X⟧) : Point k :=
  if flag then (X^a*u*b,X^a*u) else (X^a*u,X^a*u*b)
def Data.pt (p : Data k) := vec p.a p.tag p.u p.b

theorem ratio (u v : k⟦X⟧) (hu : IsUnit u) : ∃ b, v=u*b := hu.dvd

theorem present (N : ℕ) (x : Point k) :
    ∃ p : Data k, p.a ≤ N ∧ Close N x p.pt := by
  classical
  by_cases h : X^N ∣ x.1 ∧ X^N ∣ x.2
  · exact ⟨⟨N,false,1,isUnit_one,0,by simp⟩,le_rfl,
      dvd_sub h.1 (dvd_mul_right _ _),dvd_sub h.2 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)⟩
  have fail : ∃ i, ¬ (X^(i+1) ∣ x.1 ∧ X^(i+1) ∣ x.2) := by
    refine ⟨N,fun r => h ?_⟩
    exact ⟨(pow_dvd_pow _ (Nat.le_succ N)).trans r.1,(pow_dvd_pow _ (Nat.le_succ N)).trans r.2⟩
  let a := Nat.find fail
  have le : a ≤ N := Nat.find_min' fail
    (fun r => h ⟨(pow_dvd_pow _ (Nat.le_succ N)).trans r.1,
                  (pow_dvd_pow _ (Nat.le_succ N)).trans r.2⟩)
  have first : ¬ (X^(a+1) ∣ x.1 ∧ X^(a+1) ∣ x.2) := Nat.find_spec fail
  have dv : X^a ∣ x.1 ∧ X^a ∣ x.2 := by
    cases e : a with
    | zero => simp
    | succ j => exact not_not.mp (Nat.find_min fail (show j<a by omega))
  obtain ⟨⟨u,eu⟩,v,ev⟩ := dv
  by_cases hu : IsUnit u
  · obtain ⟨b,hb⟩ := ratio u v hu
    refine ⟨⟨a,false,u,hu,b,by simp⟩,le,?_⟩
    simp [Close,Data.pt,vec,eu,ev,hb,mul_assoc]
  have hz : constantCoeff k u = 0 := by
    simpa [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero] using hu
  have hv : IsUnit v := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    intro h0
    apply first
    rw [eu,ev,pow_succ]
    exact ⟨mul_dvd_mul_left _ (X_dvd_iff.mpr hz),mul_dvd_mul_left _ (X_dvd_iff.mpr h0)⟩
  obtain ⟨b,hb⟩ := ratio v u hv
  have z : constantCoeff k b = 0 := by
    rw [hb,map_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (isUnit_iff_ne_zero.mp
      (PowerSeries.isUnit_iff_constantCoeff.mp hv))
  refine ⟨⟨a,true,v,hv,b,fun _ => z⟩,le,?_⟩
  simp [Close,Data.pt,vec,eu,ev,hb,mul_assoc]
end
end Slope
