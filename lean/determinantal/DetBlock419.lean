import DetDiagonal419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

open AToricJetSpecialize419 AToricPlateauRing419
variable (k : Type) [Field k] (N : ℕ) (a : ι → ℕ)
local notation "J" => D k N
local notation "τ" => t k N

open AToricHomologyTest419
variable (cap : ∀ i, a i≤N) (h : N≤∑i,a i)
local notation "S₁" => pair (diagJet k N a) (det_diag k N a h)
def project (cap : ∀ i, a i≤N) (h : N≤∑i,a i) : (ι → J) →ₗ[J] (pair (diagJet k N a) (det_diag k N a h)).homology :=
  (cl (pair (diagJet k N a) (det_diag k N a h))).hom.comp (cycles k N a cap h)
theorem project_surj : Function.Surjective (project k N a cap h) :=
  (cl_surj S₁).comp (cycles_onto k N a cap h)

def relations (e : ι → ℕ) : Submodule J (ι → J) where
  carrier := {v | ∀ i, τ^(e i)∣v i}
  add_mem' := fun hu hv i => dvd_add (hu i) (hv i)
  zero_mem' := fun _ => dvd_zero _
  smul_mem' := fun _ _ hu i => dvd_mul_of_dvd_right (hu i) _

theorem project_kernel :
    LinearMap.ker (project k N a cap h) = relations k N (len N a) := by
  ext v
  change cl S₁ (cycles k N a cap h v) = 0 ↔ ∀ i, τ^(len N a i) ∣ v i
  rw [cl_zero_iff]
  change (∃ w : ι → J, (diagJet k N a).adjugate *ᵥ w=(cycles k N a cap h v).val) ↔ _
  have e (i : ι) : τ^(∑j ∈ Finset.univ.erase i, a j) ∣ τ^(N-a i)*v i ↔ τ^(len N a i) ∣ v i := by
    have b := cap i
    have f := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
    rw [div_reduce k N _ _ _ (by omega),show min N (∑j ∈ Finset.univ.erase i, a j) - (N-a i) = len N a i by unfold len;omega]
  constructor
  · rintro ⟨w,r⟩ i
    refine (e i).mp ⟨w i,?_⟩
    exact (cycles_apply k N a cap h v i).symm.trans ((congrFun r.symm i).trans (adj_diag k N a w i))
  · intro r
    choose w hw using fun i => (e i).mpr (r i)
    exact ⟨w,funext fun i => (adj_diag k N a w i).trans ((hw i).symm.trans (cycles_apply k N a cap h v i).symm)⟩

abbrev blocks (e : ι → ℕ) := ModuleCat.of J ((ι → J) ⧸ relations k N e)
def blockIso (cap : ∀ i, a i≤N) (h : N≤∑i,a i) : (pair (diagJet k N a) (det_diag k N a h)).homology ≅ blocks k N (len N a) :=
  ((LinearMap.quotKerEquivOfSurjective (project k N a cap h) (project_surj k N a cap h)).symm.trans
    (Submodule.quotEquivOfEq _ _ (project_kernel k N a cap h))).toModuleIso
end Det419
