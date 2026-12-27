import RxDiag419
import RxChange419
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
def lens (N a b : ℕ) (j : J) := if j=2 then a else a+b-N
def scale : vec D₀ →ₗ[D₀] vec D₀ where
  toFun := fun v j => (if j=0 then τ^(N-a) else if j=1 then τ^(N-b) else 1)*v j
  map_add' := by intros;ext; simp [mul_add]
  map_smul' := by intros;funext j;simp [mul_left_comm]

theorem sc (v : vec D₀) :
    scale k N a b v 0 = τ^(N-a)*v 0 ∧ scale k N a b v 1=τ^(N-b)*v 1 ∧ scale k N a b v 2=v 2 :=
  by simp [scale]
variable (ab : a≤b) (bn : b≤N)
include ab bn in
theorem sc_range (x : vec D₀) :
    Δ *ᵥ x=0 ↔ ∃v, scale k N a b v=x := by
  rw [diag_mul, ann k N a (by omega),ann k N b bn]
  constructor
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    refine ⟨![p,q,x 2],?_⟩
    funext j
    rcases (by decide : ∀p:J,p=0 ∨ p=1 ∨ p=2) j with rfl|rfl|rfl <;>
      simp [scale,hp,hq]
  · rintro ⟨w,rfl⟩
    rw [(sc k N a b w).1,(sc k N a b w).2.1]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

include ab bn in
theorem sc_bnd (h : N≤a+b) (v : vec D₀) :
    scale k N a b v ∈ Bnd Δ ↔ v ∈ Det419.relations k N (lens N a b) := by
  obtain ⟨e,f,g⟩ := sc k N a b v
  rw [diag_rel _ _ _ _ ab,e,f,g,Det419.div_reduce k N b (N-a) _ (by omega),
      Det419.div_reduce k N a (N-b) _ (by omega),
      show min N b-(N-a)=a+b-N by omega,show min N a-(N-b)=a+b-N by omega]
  constructor
  · rintro ⟨s,t,u⟩ p
    rcases (by decide : ∀p:J,p=0 ∨ p=1 ∨ p=2) p with rfl|rfl|rfl
    · exact s
    · exact t
    · exact u
  · exact fun c => ⟨c 0,c 1,c 2⟩
end Rect419
