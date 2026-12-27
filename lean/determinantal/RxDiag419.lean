import RxCells419
import DetBlock419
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

def diag : Mat D₀ := fun i j => if i=0 ∧ j=0 then τ^a else if i=1 ∧ j=1 then τ^b else 0
local notation "Δ" => diag k N a b
theorem diag_mul (v : vec D₀) :
    Δ *ᵥ v = 0 ↔ τ^a * v 0=0 ∧ τ^b * v 1=0 := by
  have r₀ : (Δ *ᵥ v) 0 = τ^a * v 0 := by simp [diag,mulVec,dotProduct,Fin.sum_univ_three]
  have r₁ : (Δ *ᵥ v) 1 = τ^b * v 1 := by simp [diag,mulVec,dotProduct,Fin.sum_univ_three]
  rw [←r₀,←r₁]
  exact ⟨fun h => ⟨congrFun h 0,congrFun h 1⟩,fun ⟨h,g⟩ => funext fun i =>
    ((by decide : ∀i:I,i=0 ∨ i=1) i).elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ g)⟩

theorem diag_rel (ab : a≤b) (v : vec D₀) :
    v ∈ Bnd Δ ↔ τ^b ∣ v 0 ∧ τ^a ∣ v 1 ∧ τ^a ∣ v 2 := by
  let L := Det419.relations k N (fun l : J => if l=0 then b else a)
  have le : Bnd Δ ≤ L := by
    apply byEdges
    intro i j l p
    change τ^(if p=0 then b else a) ∣ edge Δ i j l p
    by_cases e : p=0
    · subst p;rw [if_pos rfl]
      by_cases f : j=l
      · subst l;rw [edge,sub_self];exact dvd_zero _
      have d (m : J) (ne : m≠0) : τ^b ∣ Δ i m := by
        simp only [diag,ne,and_false,if_false]
        split <;> simp
      by_cases g : l=0
      · subst l;simp [edge,Pi.single_apply,Ne.symm f,d j f]
      by_cases h : j=0
      · subst j;simp [edge,Pi.single_apply,Ne.symm g,d l g];exact dvd_neg.mpr (d l g)
      simp [edge,Pi.single_apply,Ne.symm h,Ne.symm g]
    · rw [if_neg e]
      have d (m : J) : τ^a ∣ Δ i m := by
        unfold diag
        split_ifs
        · exact dvd_rfl
        · exact pow_dvd_pow _ ab
        · exact dvd_zero _
      exact dvd_sub (dvd_mul_of_dvd_left (d j) _) (dvd_mul_of_dvd_left (d l) _)
  constructor
  · intro h
    exact ⟨le h 0,le h 1,le h 2⟩
  · rintro ⟨⟨u,hu⟩,⟨w,hw⟩,⟨z,hz⟩⟩
    have e : v = u • edge Δ 1 1 0 + w • edge Δ 0 0 1 + z • edge Δ 0 0 2 := by
      funext p
      rcases (by decide : ∀p:J,p=0 ∨ p=1 ∨ p=2) p with rfl|rfl|rfl <;>
        simp [hu,hw,hz,edge,diag,Pi.single_apply,mul_comm]
    rw [e]
    exact (Bnd Δ).add_mem ((Bnd Δ).add_mem ((Bnd Δ).smul_mem _ (onEdge _ _ _ _))
      ((Bnd Δ).smul_mem _ (onEdge _ _ _ _))) ((Bnd Δ).smul_mem _ (onEdge _ _ _ _))
end Rect419
