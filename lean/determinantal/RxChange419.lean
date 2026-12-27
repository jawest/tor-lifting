import RxCells419
noncomputable section
namespace Rect419
open CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {R B : Type} [CommRing R] [CommRing B]
theorem contraction (X : Mat R) (i : I) (u v : vec R) :
    (X *ᵥ u) i • v - (X *ᵥ v) i • u ∈ Bnd X := by
  have step (j : J) : X i j • v - (X *ᵥ v) i • (Pi.single j (1:R) : vec R) ∈ Bnd X := by
    have eq : X i j • v - (X *ᵥ v) i • (Pi.single j (1:R) : vec R) =
        ∑ l, v l • edge X i j l := by
      funext p
      simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,edge,
        mulVec,dotProduct,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
      congr 1
      · simp [Pi.single_apply,mul_ite,mul_comm]
      · apply Finset.sum_congr rfl;intro k _;ring
    rw [eq]
    exact (Bnd X).sum_mem fun l _ => (Bnd X).smul_mem _ (onEdge _ _ _ _)
  have eq : (X *ᵥ u) i • v - (X *ᵥ v) i • u =
      ∑ j, u j • (X i j • v - (X *ᵥ v) i • (Pi.single j (1:R) : vec R)) := by
    funext p
    simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
      Finset.sum_sub_distrib]
    congr 1
    · unfold mulVec dotProduct
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl;intro k _;ring
    · simp [Pi.single_apply,mul_ite,mul_comm]
  rw [eq]
  exact (Bnd X).sum_mem fun j _ => (Bnd X).smul_mem _ (step j)

theorem move (P : Matrix I I R) (X : Mat R) (Q : Matrix J J R)
    (w : vec R) (h : w ∈ Bnd (P*X*Q)) : Q *ᵥ w ∈ Bnd X := by
  suffices t : Bnd (P*X*Q) ≤ (Bnd X).comap (mat Q).hom from t h
  apply byEdges
  intro i j k
  change Q *ᵥ edge (P*X*Q) i j k ∈ Bnd X
  rw [edge,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_single_one,mulVec_single_one]
  have r (l : J) : (P*X*Q) i l = ∑ s,P i s * (X *ᵥ Qᵀ l) s := by
    rw [Matrix.mul_assoc, Matrix.mul_apply];rfl
  rw [r,r,Finset.sum_smul,Finset.sum_smul,←Finset.sum_sub_distrib]
  apply (Bnd X).sum_mem
  intro s _
  rw [MulAction.mul_smul,MulAction.mul_smul,←smul_sub]
  exact (Bnd X).smul_mem _ (contraction X s _ _)

variable (P : (Matrix I I R)ˣ) (X : Mat R) (Q : (Matrix J J R)ˣ) (Y : Mat R)
    (e : Y=P.val*X*Q.val)
include e in
theorem move_iff (w : vec R) :
    Q.inv *ᵥ w ∈ Bnd Y ↔ w ∈ Bnd X := by
  constructor
  · intro h
    rw [e] at h
    simpa only [mulVec_mulVec,Q.val_inv,one_mulVec] using move _ _ _ _ h
  · intro h
    have g : X=P.inv*Y*Q.inv := by
      rw [e,←Matrix.mul_assoc,←Matrix.mul_assoc,P.inv_val,Matrix.one_mul,Matrix.mul_assoc,Q.val_inv,Matrix.mul_one]
    rw [g] at h
    exact move _ _ _ _ h
end Rect419
