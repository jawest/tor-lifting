import RxCyclic419
import RxProfile419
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
variable (Y : Mat (D k N)) (d : Small Y)
  (P : (Matrix I I (D k N))ˣ) (Q : (Matrix J J (D k N))ˣ)
  (e : Y=P.val * diag k N a b * Q.val) (ab : a≤b) (bn : b≤N)
local notation "T" => Tor k N Y d

include e ab bn in
theorem answer :
    Nonempty (T ≅ Det419.blocks k N (lens N a b)) ∧
    (∀j,(Cyclic k N T j ↔ a+b-N ≤ j) ∧ (Killed k N T j ↔ a≤j)) ∧
    (arc k N Y ↔ b=N) ∧
    (∀M, reaches k N Y M ↔ b=N ∨ M≤a+b) := by
  let f := classify k N a b Y d P Q e ab bn (threshold k N a b Y d P Q e)
  exact ⟨⟨f⟩,readings k N a b f ab bn,profile k N a b Y P Q e ab bn⟩

def Smith (W : Mat D₀) :=
  ∃ (s t : ℕ) (U : (Matrix I I D₀)ˣ) (V : (Matrix J J D₀)ˣ),
    W=U.val * diag k N s t * V.val ∧ s≤t ∧ t≤N

def Test (Z : ModuleCat D₀) := ∀ j, Cyclic k N Z j → Killed k N Z j

theorem intrinsic (smith : Smith k N Y) :
    (arc k N Y ↔ Test k N T) ∧
    (∀M, reaches k N Y M ↔ Test k N T ∨ ∀j, Cyclic k N T j → M≤N+j) := by
  obtain ⟨s,t,U,V,h,st,tn⟩ := smith
  have sum := threshold k N s t Y d U V h
  obtain ⟨_,r,ar,up⟩ := answer k N s t Y d U V h st tn
  have z : Test k N T ↔ t=N := by
    constructor
    · intro f
      have w := (r (s+t-N)).2.mp (f _ ((r _).1.mpr le_rfl))
      omega
    · intro ht j c
      apply (r j).2.mpr
      have := (r j).1.mp c
      omega
  refine ⟨ar.trans z.symm,fun M => ?_⟩
  rw [z,up]
  refine or_congr Iff.rfl ?_
  constructor
  · intro g j c
    have := (r j).1.mp c
    omega
  · intro f
    have := f (s+t-N) ((r _).1.mpr le_rfl)
    omega
end Rect419
