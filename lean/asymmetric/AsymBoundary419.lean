import AsymFamily419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

open AToricHomologyTest419
variable (k : Type) [Field k] (g : ℕ)
local notation "τ" => t k (g+2)
local notation "J" => D k (g+2)
variable (V : D k (g+2))
theorem boundaryJet : τ^2*(τ^(g+1)*V)=τ^2*(τ^g*τ^1) := by
  rw [←mul_assoc,←pow_add,t_power_zero k (by omega : g+2 ≤ 2+(g+1)),zero_mul,
    ←pow_add,←pow_add,t_power_zero k (by omega : g+2 ≤ 2+(g+1))]

local notation "P" => boundaryJet k g V
local notation "I" => incl k (g+2) 2 1 g P
local notation "S" => source k (g+2) 2 1 g P
local notation "T" => target k (g+2) 2 1 g P

theorem boundary (pos : 0<g) (hV : IsUnit (1-V)) :
    (∀ l : ℕ, kills (τ^l) (𝟙 S) ↔ 1≤l) ∧
    (∀ l : ℕ, kills (τ^l) (𝟙 T) ↔ 1≤l) ∧
    (∀ l : ℕ, kills (τ^l) I ↔ 1≤l) := by
  have hw : ordEq ((↑(1:Jˣ):J)^(2+g+1)-1*V) (τ^0) := by
    simp only [Units.val_one,one_pow,one_mul,pow_zero]
    exact fun v => iff_of_true (hV.dvd) (one_dvd _)
  have pr := family k (g+2) 2 1 g P (b₁:=2) (b₂:=g+1) (q:=1) (u:=2) (r:=1)
    (a:=2) (b:=1) 1 V 1 (by simp) rfl (by simp) rfl rfl (by omega) (by omega)
    (by omega) le_rfl (by decide) rfl hw (h:=g+3) (by omega)
  refine ⟨fun l => (pr.1 l).trans (by omega),fun l => (pr.2.1 l).trans (by omega),?_⟩
  intro l
  by_cases hl : 1≤l
  · have eq := (pr.2.2 (by omega) (l-1)).mpr (Or.inr (by omega))
    rw [show 1+(l-1)=l by omega] at eq
    exact iff_of_true eq hl
  refine iff_of_false (fun h => ?_) hl
  rw [show l=0 by omega,image_iff,pow_zero] at h
  have e : τ^1*τ=τ^2 := by rw [pow_one,pow_two]
  have y : τ^(g+1)*V=τ^2*(τ^(g-1)*V) := by
    rw [←mul_assoc,←pow_add,show 2+(g-1)=g+1 by omega]
  have full : τ^2*(τ^g-τ*(τ^(g-1)*V))=0 := by
    rw [←mul_assoc τ,←pow_succ',show g-1+1=g by omega,mul_sub,←mul_assoc,
      ←pow_add,t_power_zero k (show g+2≤2+g by omega),zero_mul,sub_zero]
  have hd := lower e.symm y (dvd_refl _) (dvd_mul_of_dvd_left
    (pow_dvd_pow τ (show 1≤g+1 by omega)) V) full 1 h
  rw [one_mul] at hd
  exact (by decide : ¬ 2≤1) ((dvd_pow_iff k (g+2) 2 1 (by omega)).mp
    (by rw [pow_one];exact hd))

end Asym419
