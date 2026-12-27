import RSIncrease
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym RankSeq Finset
namespace QuiverJet
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R] {l m n t p b : ℕ}

/-- Every relation on a maximal independent family of columns holds on all
columns. The argument stays over the domain, including the empty minor. -/
theorem span_cols (B : Mat n t R) (I : Fin b → Fin n) (J : Fin b → Fin t)
    (nz : (B.submatrix I J).det ≠ 0) (small : Minors 0 (b+1) B)
    (Z : Mat l n R) (kill : Z * B.submatrix id J = 0) : Z * B = 0 := by
  apply Matrix.ext
  intro i j
  let L : Mat (b+1) n R := Matrix.of
    (Fin.cons (Z i) (fun a => (1 : Mat n n R) (I a)))
  have low (a : Fin b) (u : Fin t) : (L * B) a.succ u = B (I a) u := by
    simpa [Matrix.mul_apply,L] using congrArg (fun M => M (I a) u) (Matrix.one_mul B)
  have top (u : Fin t) : (L * B) 0 u = (Z * B) i u := by
    simp [L,Matrix.mul_apply]
  have h := zero_dvd_iff.mp (small.left L id (Fin.cons j J))
  rw [det_succ_row_zero,sum_eq_single 0] at h
  · have E : ((L*B).submatrix id (Fin.cons j J)).submatrix Fin.succ
        (Fin.succAbove 0) = B.submatrix I J := by
      ext a c
      simp [low]
    rw [E] at h
    exact (mul_eq_zero.mp (show (Z*B) i j * (B.submatrix I J).det = 0 by
      simpa [top] using h)).resolve_right nz
  · intro a _ ha
    cases a using Fin.cases with
    | zero => contradiction
    | succ a =>
      have eq : (Z*B) i (J a) = 0 := congrArg (fun D => D i a) kill
      simp [top,eq]
  · simp

/-- Saturated complementary constraints force each product, including a
square when the outgoing and incoming arrows coincide. -/
theorem through (L : Mat m n R) (P : Mat n p R)
    (hl : ¬ Minors 0 (n-p) L) (hp : ¬ Minors 0 p P) (lp : L*P=0)
    (Z : Mat l n R) (Y : Mat n t R) (zp : Z*P=0) (ly : L*Y=0) : Z*Y=0 := by
  obtain ⟨I,J,_,_,nz⟩ := witness P hp
  apply Matrix.ext
  intro i j
  let C : Mat n (p+1) R := Matrix.of fun a => Fin.cons (Y a j) (P a)
  have small : Minors 0 (p+1) C := by
    by_contra bad
    have lc : L*C = 0 := by
      ext s u
      cases u using Fin.cases with
      | zero => simpa [Matrix.mul_apply,C] using congrArg (fun D => D s j) ly
      | succ a => simpa [Matrix.mul_apply,C] using congrArg (fun D => D s a) lp
    have := capacity L C lc hl bad
    omega
  have e : C.submatrix id (Fin.succ ∘ J) = P.submatrix id J := by ext; simp [C]
  have nn : (C.submatrix I (Fin.succ ∘ J)).det ≠ 0 := by
    have : C.submatrix I (Fin.succ ∘ J) = P.submatrix I J := by ext; simp [C]
    rw [this];exact nz
  have kill : Z * C.submatrix id (Fin.succ ∘ J) = 0 := by
    rw [e]
    exact Matrix.ext fun a v => congrArg (fun D => D a (J v)) zp
  have eq := span_cols C I (Fin.succ ∘ J) nn small Z kill
  simpa [C,Matrix.mul_apply] using congrArg (fun D => D i 0) eq
end
end QuiverJet
