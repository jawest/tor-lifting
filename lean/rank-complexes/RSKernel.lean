import RSCapacity
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym Finset
namespace RankSeq
noncomputable section
variable {m n a b : ℕ} {R : Type} [CommRing R] [Nontrivial R]

/- A kernel vector supported on coordinates outside a specified forbidden set. -/
set_option maxHeartbeats 650000 in
theorem free_aux (A : Mat m n R) (s : Finset (Fin n)) (u : ℕ) (lt : s.card+u ≤ n)
    (small : ∀ (I : Fin u → Fin m) (J : Fin u → Fin n), (∀ i, J i ∉ s) →
      (A.submatrix I J).det=0) :
    ∃ w : Fin n → R, (∀ j ∈ s, w j = 0) ∧ (∃ j, w j ≠ 0) ∧
      ∀ i, ∑ j, A i j * w j = 0 := by
  classical
  induction u with
  | zero =>
    have e := small Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
    simp at e
  | succ u ih =>
    by_cases smaller : ∀ (I : Fin u → Fin m) (J : Fin u → Fin n), (∀ i, J i ∉ s) →
        (A.submatrix I J).det = 0
    · exact ih (by omega) smaller
    push_neg at smaller
    obtain ⟨I,J,hJ,ne⟩ := smaller
    obtain ⟨e,he⟩ : ∃ e : Fin n, e ∉ s ∪ univ.image J := by
      by_contra! h
      have low := card_le_card (show (univ : Finset (Fin n)) ⊆ s ∪ univ.image J
        from fun i _ => h i)
      have high := card_union_le s (univ.image J)
      have c := card_image_le (f:=J) (s:=univ)
      simp only [card_univ,Fintype.card_fin] at low c
      omega
    simp only [mem_union,mem_image,mem_univ,true_and,not_or,not_exists] at he
    let K : Fin (u+1) → Fin n := Fin.cons e J
    have hk (t : Fin (u+1)) : K t ∉ s := by
      cases t using Fin.cases with
      | zero => exact he.1
      | succ i => simpa [K] using hJ i
    let c (t : Fin (u+1)) := (-1:R)^t.val * (A.submatrix I (K ∘ t.succAbove)).det
    let w (j : Fin n) := ∑ t, if K t = j then c t else 0
    refine ⟨w,?_,⟨e,?_⟩,?_⟩
    · intro j hj
      exact sum_eq_zero fun t _ => if_neg (fun eq : K t = j => hk t (eq.symm ▸ hj))
    · unfold w
      rw [sum_eq_single 0]
      · simpa [K,c,Function.comp_def] using ne
      · intro i _ hi
        cases i using Fin.cases with
        | zero => contradiction
        | succ j => simp [K,he.2 j]
      · simp
    · intro i
      have q := small (Fin.cons i I) K hk
      rw [det_succ_row_zero] at q
      simp only [w,Finset.mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq,mem_univ,if_true]
      convert q using 1
      apply sum_congr rfl
      intro j _
      simp only [submatrix_submatrix,submatrix_apply,Fin.cons_zero,c,
        show (Fin.cons i I ∘ Fin.succ) = I by funext t;simp]
      ac_rfl

theorem free_vec (A : Mat m n R) (small : Minors 0 (b+1) A)
    (I : Fin a → Fin n) (lt : a+b<n) :
    ∃ w : Fin n → R, (∀ j, w (I j) = 0) ∧ (∃ j, w j ≠ 0) ∧
      ∀ i, ∑ j, A i j * w j = 0 := by
  have c := card_image_le (f:=I) (s:=univ)
  rw [card_univ,Fintype.card_fin] at c
  obtain ⟨w,h,u,v⟩ := free_aux A (univ.image I) (b+1) (by omega)
    (fun J K _ => zero_dvd_iff.mp (small J K))
  exact ⟨w,fun j => h _ (mem_image_of_mem _ (mem_univ _)),u,v⟩

end
end RankSeq
