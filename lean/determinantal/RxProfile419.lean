import RxTor419
import RxLift419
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

include e in
theorem inverse : Δ = P.inv * Y * Q.inv := by
  rw [e,←Matrix.mul_assoc,←Matrix.mul_assoc,P.inv_val,Matrix.one_mul,Matrix.mul_assoc,Q.val_inv,Matrix.mul_one]

include e d in
theorem threshold : N≤a+b := by
  have h : Small Δ := by
    rw [inverse k N a b Y P Q e];exact small_mul _ _ _ d
  have t := square_zero _ h
  rw [square_diag,Det419.diagJet,det_diagonal,Fin.prod_univ_two] at t
  change τ^a * τ^b=0 at t
  rw [←pow_add] at t
  exact (dvd_pow_iff k N N _ le_rfl).mp (by rw [t];exact dvd_zero _)

include e in
theorem make_arc (z : b=N) : arc k N Y := by
  obtain ⟨U,f⟩ := Det419.any_preimage k N P.val
  obtain ⟨V,g⟩ := Det419.any_preimage k N Q.val
  apply of_polynomial k N Y (U * two (Polynomial.X^a) 0 * V)
  · rw [rect_map,rect_map,two_map,map_pow,map_zero,e,z]
    have t : two ((jetMk k N) Polynomial.X ^ a) 0=diag k N a N := by
      change two (τ^a) 0=two (τ^a) (τ^N)
      rw [t_nil]
    rw [t]
    exact congrArg₂ (· * ·) (congrArg (· * diag k N a N) f) g
  · exact small_mul _ _ _ (two_small (mul_zero _))

include e ab bn in
theorem profile :
    (arc k N Y ↔ b=N) ∧ (∀M, reaches k N Y M ↔ b=N ∨ M≤a+b) := by
  have u (M) (g : reaches k N Y M) (h : b<N) : M≤a+b := by
    apply upper k N a b ab h
    rw [inverse k N a b Y P Q e]
    exact multiply _ _ _ _ _ _ g
  refine ⟨⟨fun h => ?_,make_arc k N a b Y P Q e⟩,fun M => ⟨fun g => ?_,?_⟩⟩
  · by_contra b'
    have t := u (a+b+1) (arc_reach _ _ _ h _) (by omega)
    omega
  · by_cases t : b=N
    · exact Or.inl t
    exact Or.inr (u M g (by omega))
  · rintro (z|h)
    · exact arc_reach k N Y (make_arc k N a b Y P Q e z) M
    rw [e];exact multiply _ _ _ _ _ _ (lower k N a b M h)
end Rect419
