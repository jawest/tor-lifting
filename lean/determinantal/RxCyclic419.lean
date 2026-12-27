import RxCompute419
import DetAnn419
noncomputable section
namespace Rect419
open CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {R B : Type} [CommRing R] [CommRing B]
open AToricJetSpecialize419 AToricPlateauRing419
variable (k : Type) [Field k] (N a b : ℕ)
local notation "D₀" => D k N
local notation "τ" => t k N
local notation "Δ" => diag k N a b

def Cyclic (T : ModuleCat D₀) (j : ℕ) :=
  ∃ x : T, ∀ v : T, ∃ r : D₀, τ^j • v = r • (τ^j • x)

def Killed (T : ModuleCat D₀) (j : ℕ) := ∀v : T, τ^j • v = 0

theorem divide (r s : D₀) : r∣s ∨ s∣r := by
  obtain ⟨l,_,u,rfl⟩ := AToricPlateauVal419.power_normal_form k N r
  obtain ⟨m,_,v,rfl⟩ := AToricPlateauVal419.power_normal_form k N s
  have one {p q : ℕ} (U V : D₀ˣ) (le : p≤q) : τ^p*U.val ∣ τ^q*V.val := by
    obtain ⟨w,h⟩ := pow_dvd_pow τ le
    refine ⟨U.inv*(w*V.val),?_⟩
    rw [←mul_assoc, mul_assoc (τ^p),U.val_inv,mul_one,←mul_assoc,h]
  exact (le_total l m).imp (one u v) (one v u)

theorem comparable {T : ModuleCat D₀} {j : ℕ} (h : Cyclic k N T j) (x y : T) :
    (∃ r : D₀, τ^j • x = r • (τ^j • y)) ∨ (∃ r : D₀, τ^j • y = r • (τ^j • x)) := by
  obtain ⟨v,f⟩ := h
  obtain ⟨r,xr⟩ := f x
  obtain ⟨s,ys⟩ := f y
  rw [xr,ys]
  rcases divide k N r s with ⟨t,rfl⟩|⟨t,rfl⟩
  · right;exact ⟨t,by rw [mul_comm, MulAction.mul_smul]⟩
  · left;exact ⟨t,by rw [mul_comm, MulAction.mul_smul]⟩

theorem cyclic_map {T U : ModuleCat D₀} (f : T ≅ U) {j : ℕ} (h : Cyclic k N T j) :
    Cyclic k N U j := by
  obtain ⟨v,g⟩ := h
  refine ⟨f.hom v,fun w => ?_⟩
  obtain ⟨r,eq⟩ := g (f.inv w)
  exact ⟨r,by simpa only [map_smul,CategoryTheory.Iso.inv_hom_id_apply] using congrArg f.hom eq⟩

local notation "L" => Det419.relations k N (lens N a b)
local notation "F" => Det419.blocks k N (lens N a b)
theorem cyclic_blocks (ab : a≤b) (bn : b≤N) (j : ℕ) :
    Cyclic k N F j ↔ a+b-N ≤ j := by
  let m := (L).mkQ
  have le : a+b-N≤N := by omega
  have eq (x y : vec D₀) (r : D₀) :
      τ^j • m x = r • (τ^j • m y) ↔
        ∀i, τ^(lens N a b i) ∣ τ^j*x i-r*(τ^j*y i) := by
    rw [←sub_eq_zero,←map_smul,←map_smul,←map_smul,←map_sub]
    exact Submodule.Quotient.mk_eq_zero L
  constructor
  · intro h
    let x : vec D₀ := ![1,0,0]
    let y : vec D₀ := ![0,1,0]
    apply (dvd_pow_iff k N _ _ le).mp
    rcases comparable _ _ h (m x) (m y) with ⟨r,w⟩|⟨r,w⟩
    · simpa [x,y,lens] using (eq x y r).mp w 0
    · simpa [x,y,lens] using (eq y x r).mp w 1
  · intro t
    let x : vec D₀ := ![0,0,1]
    refine ⟨m x,fun w => ?_⟩
    obtain ⟨v,rfl⟩ := (L).mkQ_surjective w
    refine ⟨v 2,(eq v x _).mpr ?_⟩
    intro i
    rcases (by decide : ∀p:J,p=0 ∨ p=1 ∨ p=2) i with rfl|rfl|rfl
    · simpa [x,lens] using dvd_mul_of_dvd_left (pow_dvd_pow τ t) (v 0)
    · simpa [x,lens] using dvd_mul_of_dvd_left (pow_dvd_pow τ t) (v 1)
    · simp [x,mul_comm]

theorem readings {T : ModuleCat D₀} (f : T ≅ F) (ab : a≤b) (bn : b≤N) (j : ℕ) :
    (Cyclic k N T j ↔ a+b-N ≤ j) ∧ (Killed k N T j ↔ a≤j) := by
  have mx (i : J) : lens N a b i ≤ lens N a b 2 := by
    change lens N a b i≤a; unfold lens; split <;> omega
  refine ⟨Iff.trans ⟨cyclic_map k N f,cyclic_map k N f.symm⟩ (cyclic_blocks k N a b ab bn j),?_⟩
  unfold Killed
  rw [Det419.kill k N _ mx f]
  exact dvd_pow_iff k N _ _ (by change a≤N;omega)
end Rect419
