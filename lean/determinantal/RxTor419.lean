import RxCompute419
import RxExact419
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
open AToricHomologyTest419
variable (Y : Mat (D k N)) (d : Small Y)
  (P : (Matrix I I (D k N))ˣ) (Q : (Matrix J J (D k N))ˣ)
  (e : Y=P.val * diag k N a b * Q.val) (ab : a≤b) (bn : b≤N)
local notation "Z" => pair Y d

include e in
theorem normalize (v : vec D₀) :
    Y *ᵥ v=0 ↔ Δ *ᵥ (Q.val *ᵥ v)=0 := by
  rw [e,←mulVec_mulVec,←mulVec_mulVec]
  constructor
  · intro h
    have t := congrArg (fun z => P.inv *ᵥ z) h
    dsimp only at t
    rw [mulVec_mulVec,P.inv_val,one_mulVec,mulVec_zero] at t
    exact t
  · intro h;rw [h,mulVec_zero]

def reps (e : Y=P.val*Δ*Q.val) (ab : a≤b) (bn : b≤N) : vec D₀ →ₗ[D₀] LinearMap.ker (pair Y d).g.hom :=
  (((mat Q.inv).hom).comp (scale k N a b)).codRestrict _ (by
    intro v
    change Y *ᵥ (Q.inv *ᵥ scale k N a b v)=0
    rw [normalize k N a b Y P Q e,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,Q.val_inv,Matrix.mul_one,
      sc_range k N a b ab bn]
    exact ⟨v,rfl⟩)

def project (e : Y=P.val*Δ*Q.val) (ab : a≤b) (bn : b≤N) : vec D₀ →ₗ[D₀] (pair Y d).homology :=
  (cl (pair Y d)).hom.comp (reps k N a b Y d P Q e ab bn)
local notation "π₀" => project k N a b Y d P Q e ab bn

theorem onto : Function.Surjective π₀ := by
  intro v
  obtain ⟨w,rfl⟩ := cl_surj Z v
  have h : Y *ᵥ w.val=0 := w.property
  rw [normalize k N a b Y P Q e,sc_range k N a b ab bn] at h
  obtain ⟨u,r⟩ := h
  refine ⟨u,congrArg (cl Z) (show reps k N a b Y d P Q e ab bn u=w from Subtype.ext ?_)⟩
  change Q.inv *ᵥ scale k N a b u=w.val
  rw [r,mulVec_mulVec,Q.inv_val,one_mulVec]

theorem kernel (h : N≤a+b) :
    LinearMap.ker π₀ = Det419.relations k N (lens N a b) := by
  ext v
  change cl Z (reps k N a b Y d P Q e ab bn v)=0 ↔ _
  rw [cl_zero_iff]
  change Q.inv *ᵥ scale k N a b v ∈ Bnd Y ↔ _
  rw [move_iff _ _ _ _ e,sc_bnd _ _ _ _ ab bn h]

local instance jetAlg : Algebra k D₀ := ((jetMk k N).comp Polynomial.C).toAlgebra
abbrev Tor := Tor1 (X k) (small k) (point k Y d)

def classify (e : Y=P.val*Δ*Q.val) (ab : a≤b) (bn : b≤N) (h : N≤a+b) :
    Tor k N Y d ≅ Det419.blocks k N (lens N a b) :=
  actual k Y d ≪≫ ((LinearMap.quotKerEquivOfSurjective (project k N a b Y d P Q e ab bn)
    (onto k N a b Y d P Q e ab bn)).symm.trans
    (Submodule.quotEquivOfEq _ _ (kernel k N a b Y d P Q e ab bn h))).toModuleIso
end Rect419
