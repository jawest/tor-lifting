import RSGlue
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace RankSeq
noncomputable section
variable {k : Type} [Field k] {m n r N M : ℕ}

abbrev Mat (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
theorem schur (A : Mat m n k⟦X⟧) (i : Fin m) (j : Fin n)
    (w : Fin m → k⟦X⟧) (hw : ∀ t, A t j = A i j * w t)
    (I : Fin r → Fin m) (J : Fin r → Fin n) :
    (A.submatrix (Fin.cons i I) (Fin.cons j J)).det =
      A i j * ((Matrix.of (fun t b => A t b - w t * A i b)).submatrix I J).det := by
  let B := A.submatrix (Fin.cons i I) (Fin.cons j J)
  let c : Fin (r+1) → k⟦X⟧ := Fin.cons 0 (fun s => -w (I s))
  let C := Matrix.of (fun t b => B t b + c t * B 0 b)
  have eq : C.det = B.det :=
    det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have z (t : Fin (r+1)) (h : t ≠ 0) : C t 0 = 0 := by
    cases t using Fin.cases with
    | zero => contradiction
    | succ u => simp [C,B,c,hw (I u),mul_comm]
  change B.det = _
  rw [←eq,det_succ_column_zero,Finset.sum_eq_single 0]
  · have e : C.submatrix (Fin.succAbove 0) Fin.succ =
        (Matrix.of (fun t b => A t b - w t * A i b)).submatrix I J := by
      apply Matrix.ext
      intro t b
      simp [C,B,c,sub_eq_add_neg]
    rw [e]
    simp [C,c,B]
  · intro t _ h; rw [z _ h,mul_zero,zero_mul]
  · simp

theorem narrow (L : Mat m r k⟦X⟧) (R : Mat r n k⟦X⟧) :
    Minors 0 (r+1) (L*R) := by
  apply Minors.right _ R
  refine from_inj ?_
  intro I J _ inj
  have h := Fintype.card_le_of_injective J inj
  simp at h

theorem factor_thin (r : ℕ) (A : Mat m n k⟦X⟧)
    (h : Minors (X^((r+1)*(N-1)+1)) (r+1) A) :
    ∃ (L : Mat m r k⟦X⟧) (R : Mat r n k⟦X⟧), Near N (L*R) A := by
  induction r generalizing A with
  | zero =>
    refine ⟨0,0,?_⟩
    intro i j
    have e : X^((0+1)*(N-1)+1) ∣ A i j := by
      have u : X^((0+1)*(N-1)+1) ∣ (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det :=
        h (fun _ => i) (fun _ => j)
      rw [det_fin_one] at u
      exact u
    simpa using (pow_dvd_pow _ (show N ≤ (0+1)*(N-1)+1 by omega)).trans e
  | succ r ih =>
    by_cases stop : High N A
    · exact ⟨0,0,fun i j => by simpa using stop i j⟩
    obtain ⟨i,j,d,_,lt,lower,small,_⟩ := pivot A stop
    choose w hw using fun t => small.trans (lower t j)
    have nz : A i j ≠ 0 := by
      intro he
      rw [he,zero_dvd_iff] at small
      exact (pow_ne_zero d X_ne_zero) small
    let C := Matrix.of (fun t b => A t b - w t * A i b)
    have rest : Minors (X^((r+1)*(N-1)+1)) (r+1) C := by
      intro I J
      apply (mul_dvd_mul_iff_left nz).mp
      have p := h (Fin.cons i I) (Fin.cons j J)
      rw [schur A i j w hw I J] at p
      refine (mul_dvd_mul small (dvd_refl _)).trans ?_
      rw [←pow_add]
      exact (pow_dvd_pow _ (show d + ((r+1)*(N-1)+1) ≤ (r+1+1)*(N-1)+1 by
        rw [Nat.succ_mul (r+1)]; omega)).trans p
    obtain ⟨L,R,near⟩ := ih C rest
    refine ⟨Matrix.of (fun t => Fin.cons (w t) (fun b => L t b)),
      Matrix.of (Fin.cons (A i) (fun u => R u)),?_⟩
    intro t b
    have e := near t b
    simp only [C,Matrix.mul_apply,of_apply] at e ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    convert e using 1
    abel

theorem large (A : Mat m n k⟦X⟧) (h : Minors (X^M) (r+1) A)
    (lt : (r+1)*(N-1) < M) :
    ∃ B, Near N B A ∧ Minors 0 (r+1) B := by
  obtain ⟨L,R,e⟩ := factor_thin (N:=N) r A (fun I J => (pow_dvd_pow _ lt).trans (h I J))
  exact ⟨_,e,narrow L R⟩

theorem bound {v : ℕ → ℕ} (A : Maps v k) (r : ℕ → ℕ)
    (high : 2*N-1 ≤ M) (enough : ∀ i, r i < v i → r i < v (i+1) →
      (r i + 1)*(N-1) < M) (lift : Together N r A (X^M)) : Together N r A 0 := by
  have ⟨pairs,small⟩ := (finite_test _ _).mp lift
  refine (arc_test _ _).mpr ⟨fun i => (arc_iff high).mpr (pairs i),?_⟩
  intro i
  obtain ⟨D,d,g⟩ := small i
  by_cases active : r i < v i ∧ r i < v (i+1)
  · obtain ⟨B,e,b⟩ := large D g (enough i active.1 active.2)
    exact ⟨B,(near_iff _ _).mpr (((near_iff _ _).mp e).trans ((near_iff _ _).mp d)),b⟩
  refine ⟨D,d,from_inj ?_⟩
  intro I J iI iJ
  apply (active ?_).elim
  exact ⟨by simpa using Fintype.card_le_of_injective I iI,
    by simpa using Fintype.card_le_of_injective J iJ⟩
end
end RankSeq
