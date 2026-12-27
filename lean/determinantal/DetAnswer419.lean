import DetAdj419
import DetArc419
import DetAmbiguity419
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


variable (Y : Matrix ι ι (D k N)) (d : Y.det=0) (U V : (Matrix ι ι (D k N))ˣ)
  (e : Y=U.val*diagJet k N a*V.val) {p : ι}
  (cap : ∀i,a i≤N) (top : ∀i,a i≤a p)

include e d in
theorem threshold : N ≤ ∑ i,a i := by
  have f : U.inv*Y*V.inv = diagJet k N a := by
    rw [e,←Matrix.mul_assoc,←Matrix.mul_assoc,U.inv_val,Matrix.one_mul,Matrix.mul_assoc,V.val_inv,Matrix.mul_one]
  have z : (diagJet k N a).det=0 := by rw [←f,det_mul,det_mul,d,mul_zero,zero_mul]
  rw [diagJet,det_diagonal,Finset.prod_pow_eq_pow_sum] at z
  exact (dvd_pow_iff k N _ _ le_rfl).mp (by rw [z];exact dvd_zero _)

include e cap top in
theorem arc_iff : arc k N Y ↔ a p=N := by
  have b := cap p
  constructor
  · intro g
    by_contra f
    have h := reach_of_arc k N Y g ((∑i,a i)+1)
    have := (visible k N a Y U V e (fun i => by have := top i;omega) _).mp h
    omega
  · exact fun z => series k N Y (zero_column k N a Y U V e z)

include e cap top d in
theorem answer :
    Nonempty (Tor k N Y d ≅ blocks k N (len N a)) ∧
    (∀i,len N a i ≤ len N a p) ∧
    (arc k N Y ↔ τ^(len N a p) ∈ minors Y) ∧
    (∀ M, reaches k N Y M ↔ arc k N Y ∨ M ≤ max (∑i,len N a i) (N+len N a p)) ∧
    (3 ≤ Fintype.card ι → (∀i,0<a i) →
      (arc k N Y ↔ len N a p=N ∨ (0<len N a p ∧ (∑i,len N a i)=2*len N a p))) ∧
    (N=1 → arc k N Y) := by
  have h := threshold k N a Y d U V e
  have g := arc_iff k N a Y U V e cap top
  have pr := profile cap h top
  refine ⟨⟨classify k N a Y d U V e cap h⟩,pr.1,g.trans (bit k N a Y U V e cap h top).symm,
    fun M => ?_,fun size pos => g.trans (centered cap h top size pos),fun one => ?_⟩
  · by_cases x : arc k N Y
    · exact iff_of_true (reach_of_arc k N Y x M) (Or.inl x)
    have b := cap p
    have ne := mt g.mpr x
    rw [or_iff_right x,visible k N a Y U V e (fun i => by have := top i;omega),←pr.2.2 (by omega)]
  · apply g.mpr
    by_contra f
    have b := cap p
    have zero : a=0 := funext fun i => by have := top i; change a i=0;omega
    rw [zero] at h
    simp at h
    omega

end Det419
