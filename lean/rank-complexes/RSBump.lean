import RSCapacity
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym Finset
namespace RankSeq
noncomputable section
variable {m n a : ℕ} {R : Type} [CommRing R]

def bump (A : Mat m n R) (u : Fin m → R) (v : Fin n → R) : Mat m n R :=
  Matrix.of (fun i j => A i j + u i * v j)

theorem drop_minor (A : Mat m n R) (a : ℕ) (small : Minors 0 a A) : Minors 0 (a+1) A := by
  intro I J
  rw [zero_dvd_iff,det_succ_row_zero]
  apply sum_eq_zero
  intro j _
  rw [submatrix_submatrix,zero_dvd_iff.mp (small _ _),mul_zero]

set_option maxHeartbeats 700000 in
theorem bump_small (A : Mat m n R) (u : Fin m → R) (v : Fin n → R)
    (small : Minors 0 (a+1) A) : Minors 0 (a+1+1) (bump A u v) := by
  intro I J
  rw [zero_dvd_iff]
  let B : Mat (a+1+1+1) (a+1+1+1) R := Matrix.of
    (Fin.cons (Fin.cons 1 (fun j => -(v (J j))))
      (fun i => Fin.cons (u (I i)) (fun j => A (I i) (J j))))
  have z : B.det = 0 := by
    rw [det_succ_column_zero]
    apply sum_eq_zero
    intro i _
    apply mul_eq_zero_of_right
    cases i using Fin.cases with
    | zero =>
      have eq : B.submatrix (Fin.succAbove 0) Fin.succ = A.submatrix I J := by
        apply Matrix.ext; intro i j; simp [B]
      rw [eq]
      exact zero_dvd_iff.mp (drop_minor _ _ small I J)
    | succ i =>
      rw [det_succ_row_zero]
      apply sum_eq_zero
      intro j _
      apply mul_eq_zero_of_right
      have eq : (B.submatrix i.succ.succAbove Fin.succ).submatrix Fin.succ j.succAbove =
          A.submatrix (I ∘ i.succAbove) (J ∘ j.succAbove) := by
        apply Matrix.ext; intro k l; simp [B,Fin.succ_succAbove_succ]
      rw [eq]
      exact zero_dvd_iff.mp (small _ _)
  let c : Fin (a+1+1+1) → R := Fin.cons 0 (fun i => -(u (I i)))
  let C := Matrix.of (fun i j => B i j + c i * B 0 j)
  have ce : C.det = B.det := det_eq_of_forall_row_eq_smul_add_const c 0
    (by simp [c]) (fun _ _ => rfl)
  have eq : C.submatrix (Fin.succAbove 0) Fin.succ = (bump A u v).submatrix I J := by
    apply Matrix.ext; intro i j; simp [C,B,c,bump]
  rw [←ce,det_succ_column_zero,sum_eq_single 0] at z
  · rw [eq] at z
    simpa [C,B,c] using z
  · intro i _ hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ i => simp [C,B,c]
  · simp

theorem bump_large [IsDomain R] (A : Mat m n R) (u : Fin m → R) (v : Fin n → R)
    (small : Minors 0 (a+1) A) (I : Fin a → Fin m) (J : Fin a → Fin n)
    (e : (A.submatrix I J).det ≠ 0)
    (hu : ∀ i, u (I i)=0) (hv : ∀ j, v (J j)=0)
    (i : Fin m) (j : Fin n) (hi : u i ≠ 0) (hj : v j ≠ 0) :
    ¬Minors 0 (a+1) (bump A u v) := by
  intro bad
  have h := zero_dvd_iff.mp (bad (Fin.cons i I) (Fin.cons j J))
  have h0 := zero_dvd_iff.mp (small (Fin.cons i I) (Fin.cons j J))
  have diff := congrArg₂ (fun x y : R => x - y) h h0
  dsimp only at diff
  rw [det_succ_row_zero,det_succ_row_zero,←sum_sub_distrib,sum_eq_single 0] at diff
  · have eq (B : Mat m n R) : (B.submatrix (Fin.cons i I) (Fin.cons j J)).submatrix
        Fin.succ (Fin.succAbove 0) = B.submatrix I J := by
      apply Matrix.ext; intro x y; simp
    have sub : (bump A u v).submatrix I J = A.submatrix I J := by
      apply Matrix.ext; intro x y; simp [bump,hu]
    rw [eq,eq,sub] at diff
    have f : u i * v j * (A.submatrix I J).det = 0 := by
      simpa [bump,add_mul] using diff
    exact (mul_ne_zero (mul_ne_zero hi hj) e) f
  · intro b _ hb
    have eq : ((bump A u v).submatrix (Fin.cons i I) (Fin.cons j J)).submatrix
        Fin.succ b.succAbove = (A.submatrix (Fin.cons i I) (Fin.cons j J)).submatrix
        Fin.succ b.succAbove := by
      apply Matrix.ext; intro x y; simp [bump,hu]
    rw [eq]
    cases b using Fin.cases with
    | zero => contradiction
    | succ b => simp [bump,hv]
  · simp
end
end RankSeq
