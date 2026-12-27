import DetBase419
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

def len (N : ℕ) (a : ι → ℕ) (i : ι) := min (a i) ((∑ j, a j)-N)
def diagJet : Matrix ι ι J := diagonal fun i => τ^(a i)
theorem det_diag (h : N≤∑i,a i) : (diagJet k N a).det=0 := by
  rw [diagJet,det_diagonal,Finset.prod_pow_eq_pow_sum]
  exact t_power_zero k h

theorem adj_diag (v : ι → J) (i : ι) :
    ((diagJet k N a).adjugate *ᵥ v) i=τ^(∑j ∈ Finset.univ.erase i, a j)*v i := by
  rw [diagJet,adjugate_diagonal,mulVec_diagonal,Finset.prod_pow_eq_pow_sum]

theorem div_reduce (b c : ℕ) (u : J) (hc : c≤min N b) :
    τ^b∣τ^c*u ↔ τ^(min N b-c)∣u := by
  let d := min N b
  have hd : d≤N := min_le_left _ _
  have eq : τ^b=τ^d := by
    by_cases e : b≤N
    · rw [show d=b from min_eq_right e]
    rw [t_power_zero k (by omega : N≤b),show d=N from min_eq_left (by omega),t_nil]
  have e₁ := ann k N (N-d) (by omega) (τ^c*u)
  have e₂ := ann k N (N-d+c) (by unfold d at *;omega) u
  rw [show N-(N-d)=d by omega,←mul_assoc,←pow_add] at e₁
  rw [show N-(N-d+c)=d-c by omega] at e₂
  rw [eq,←e₁,e₂]

variable (cap : ∀ i, a i≤N) (h : N≤∑i,a i)

def cycles (cap : ∀ i, a i≤N) (h : N≤∑i,a i) :
    (ι → J) →ₗ[J] LinearMap.ker (pair (diagJet k N a) (det_diag k N a h)).g.hom :=
  (action (diagonal (fun i => τ^(N-a i)))).hom.codRestrict _ (by
    intro v
    change (diagJet k N a) *ᵥ (diagonal (fun i => τ^(N-a i)) *ᵥ v) = 0
    funext i
    rw [diagJet,mulVec_diagonal,mulVec_diagonal,←mul_assoc,←pow_add,Nat.add_sub_of_le (cap i),t_nil,zero_mul]
    rfl)

theorem cycles_apply (v : ι → J) (i : ι) :
    (cycles k N a cap h v).val i=τ^(N-a i)*v i := by
  change (diagonal (fun j => τ^(N-a j)) *ᵥ v) i = _
  rw [mulVec_diagonal]

theorem cycles_onto : Function.Surjective (cycles k N a cap h) := by
  intro u
  have e (i : ι) : τ^(N-a i)∣u.val i := by
    have b : diagJet k N a *ᵥ u.val = 0 := u.property
    have eq : (diagJet k N a *ᵥ u.val) i = 0 := congrFun b i
    exact (ann k N _ (cap i) _).mp ((mulVec_diagonal (fun j => τ^(a j)) u.val i).symm.trans eq)
  choose v hv using e
  exact ⟨v,Subtype.ext (funext fun i => (cycles_apply k N a cap h v i).trans (hv i).symm)⟩
end Det419
