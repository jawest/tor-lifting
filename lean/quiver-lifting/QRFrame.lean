import QRSpan
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym RankSeq Finset
namespace QuiverJet
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R] {m n t p c : ℕ}

/-- Complete the incoming columns to p independent directions inside ker A.
Each annihilator of the directions also kills B. -/
theorem extend_in (A : Mat m n R) (B : Mat n t R)
    (eq : A*B=0) (sa : Minors 0 (c+1) A)
    (sb : Minors 0 (p+1) B) (room : p+c ≤ n) :
    ∃ P : Mat n p R, (∃ I : Fin p → Fin n, (P.submatrix I id).det ≠ 0) ∧
      A*P=0 ∧ ∀ l, ∀ Z : Mat l n R, Z*P=0 → Z*B=0 := by
  induction p with
  | zero =>
    refine ⟨0,⟨Fin.elim0,by simp⟩,Matrix.mul_zero _,?_⟩
    intro l Z _
    exact span_cols B Fin.elim0 Fin.elim0 (by simp) sb Z (by ext i j; exact Fin.elim0 j)
  | succ p ih =>
    by_cases low : Minors 0 (p+1) B
    · obtain ⟨P,⟨I,d⟩,ap,back⟩ := ih low (by omega)
      obtain ⟨w,w0,⟨j,hj⟩,aw⟩ := free_vec A sa I (by omega)
      let Q : Mat n (p+1) R := Matrix.of fun i => Fin.cons (w i) (P i)
      refine ⟨Q,⟨Fin.cons j I,?_⟩,?_,?_⟩
      · rw [det_succ_column_zero,sum_eq_single 0]
        · have h : (Q.submatrix (Fin.cons j I) id).submatrix
              (Fin.succAbove 0) Fin.succ = P.submatrix I id := by
            ext; simp [Q]
          rw [h]
          simpa [Q] using mul_ne_zero hj d
        · intro i _ hi
          cases i using Fin.cases with
          | zero => contradiction
          | succ i => simp [Q,w0]
        · simp
      · ext i j
        cases j using Fin.cases with
        | zero => simpa [Matrix.mul_apply,Q] using aw i
        | succ a => simpa [Matrix.mul_apply,Q] using congrArg (fun D => D i a) ap
      intro l Z kill
      apply back
      ext i j
      simpa [Matrix.mul_apply,Q] using congrArg (fun D => D i j.succ) kill
    obtain ⟨I,J,_,_,d⟩ := witness B low
    refine ⟨B.submatrix id J,⟨I,d⟩,?_,fun l Z => span_cols B I J d sb Z⟩
    exact Matrix.ext fun i j => congrArg (fun D => D i (J j)) eq

variable {k : Type} [Field k]
omit [IsDomain R] in
theorem columns (A : Mat n p R) : Minors 0 (p+1) A := by
  apply from_inj
  intro _ J _ hj
  have := Fintype.card_le_of_injective J hj
  simp at this

structure Frame (k : Type) [Field k] (n p : ℕ) where
  L : Mat (n-p) n k⟦X⟧
  P : Mat n p k⟦X⟧
  fullL : ¬ Minors 0 (n-p) L
  fullP : ¬ Minors 0 p P
  zero : L * P = 0

theorem frame (A : Mat m n k⟦X⟧) (B : Mat n t k⟦X⟧)
    (eq : A*B=0) (sa : Minors 0 (c+1) A)
    (sb : Minors 0 (p+1) B) (room : p+c ≤ n) :
    ∃ S : Frame k n p, A*S.P=0 ∧ S.L*B=0 := by
  obtain ⟨P,⟨I,d⟩,ap,back⟩ := extend_in A B eq sa sb room
  obtain ⟨L,_,⟨_,full⟩,_,lp⟩ := increase (N:=0) (a:=n-p) (b:=0)
    (0 : Mat 0 (n-p) k⟦X⟧) (0 : Mat (n-p) n k⟦X⟧) P
    (fun _ _ => by simp) (columns P) (by omega) (by omega)
    (fun _ _ => by simp) (Matrix.mul_zero _) (Matrix.zero_mul _)
  exact ⟨⟨L,P,full,fun h => d (zero_dvd_iff.mp (h I id)),lp⟩,ap,back _ L lp⟩

theorem fill {a b u N : ℕ} (S : Frame k m b) (T : Frame k n u) (D : Mat m n k⟦X⟧)
    (bnd : a ≤ b) (room : b ≤ m) (fit : a+u ≤ n)
    (small : Minors 0 (a+1) D) (left : S.L*D=0) (right : D*T.P=0) :
    ∃ F, Near N F D ∧ ExactRank a F ∧ S.L*F=0 ∧ F*T.P=0 :=
  increase S.L D T.P (by simpa using (columns S.Lᵀ).transpose)
    (columns T.P) (by omega) fit small left right
end
end QuiverJet
