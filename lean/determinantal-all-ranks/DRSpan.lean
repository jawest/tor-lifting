import DRMinor

namespace SmithJet
open Finset Matrix
noncomputable section
variable {B : Type} [CommRing B] {N m n r : ℕ} {a : ℕ → ℕ} {t : B}

theorem cofs_upper (asc : Monotone a) {v : Fin n → B} (hv : v ∈ cofs (smith m n t a) r)
    (j : Fin n) : t^beta N r a j.val ∣ v j := by
  induction hv using Submodule.span_induction with
  | zero => exact dvd_zero _
  | add _ _ _ _ h₁ h₂ => exact dvd_add h₁ h₂
  | smul c _ _ h => exact dvd_mul_of_dvd_right h c
  | mem w hw =>
    obtain ⟨I,J,l,_,hj,out,rfl⟩ := hw
    rw [signed,Pi.add_apply,Finset.sum_apply]
    apply dvd_add
    · rw [Pi.single_apply]
      split
      · subst l; exact skipdiv asc I J hj _ out
      exact dvd_zero _
    apply dvd_sum
    intro i _
    rw [Pi.single_apply]
    split
    · subst j
      apply dvd_neg.mpr
      apply skipdiv asc
      · intro k p e
        by_cases k0 : k=i <;> by_cases p0 : p=i <;>
          simp only [Function.update_apply,k0,p0,if_true,if_false] at e
        · exact k0.trans p0.symm
        · exact (out _ e.symm).elim
        · exact (out _ e).elim
        exact hj e
      intro k
      rw [Function.update_apply]
      split
      · exact (out i).symm
      exact hj.ne ‹_›
    exact dvd_zero _

theorem cofs_low (hm : r<m) (hn : r<n) (j : Fin n) :
    Pi.single j (t^skip a r j.val) ∈ cofs (smith m n t a) r := by
  let u := (pick r j.val).orderEmbOfFin (picked r j.val).1
  have mem (i : Fin r) : u i ∈ pick r j.val := orderEmbOfFin_mem _ _ i
  have lt (i : Fin r) : u i<r+1 := mem_range.mp ((picked r j.val).2.2 (mem i))
  let I : Fin r → Fin m := fun i => ⟨u i,by have := lt i;omega⟩
  let J : Fin r → Fin n := fun i => ⟨u i,by have := lt i;omega⟩
  have inj : Function.Injective J := fun _ _ e => u.injective (congrArg (@Fin.val n) e)
  have out (i : Fin r) : u i≠j.val := fun h => (picked r j.val).2.1 (h ▸ mem i)
  apply Submodule.subset_span
  refine ⟨I,J,j,fun _ _ e => u.injective (congrArg (@Fin.val m) e),inj,
    fun i e => out i (congrArg Fin.val e),?_⟩
  have card : skip a r j.val=∑ i,a (J i).val := by
    unfold skip
    have e : univ.image u=pick r j.val := image_orderEmbOfFin_univ _ _
    rw [←e,sum_image u.injective.injOn]
  rw [signed,aligned I J inj (fun _ => rfl),card,eq_comm,add_eq_left]
  apply sum_eq_zero
  intro i _
  have e : ((smith m n t a).submatrix I (Function.update J i j)).det=0 := by
    apply det_eq_zero_of_column_eq_zero i
    intro k
    simp only [smith,submatrix_apply,of_apply,Function.update_self]
    exact if_neg (out k)
  rw [e,neg_zero,Pi.single_zero]

theorem cofs_iff (asc : Monotone a) (nil : t^N=0) (hm : r<m) (hn : r<n) (v : Fin n → B) :
    v ∈ cofs (smith m n t a) r ↔ ∀ j,t^beta N r a j.val ∣ v j := by
  refine ⟨fun h => cofs_upper asc h,fun h => ?_⟩
  have single (i : Fin n) : Pi.single i (v i) ∈ cofs (smith m n t a) r := by
    obtain ⟨w,hw⟩ := h i
    unfold beta at hw
    by_cases e : N≤skip a r i.val
    · rw [min_eq_left e,nil,zero_mul] at hw
      rw [hw,Pi.single_zero];exact Submodule.zero_mem _
    rw [min_eq_right (le_of_not_ge e),mul_comm] at hw
    have eq : Pi.single i (v i) = w • (Pi.single i (t^skip a r i.val) : Fin n → B) := by
      ext j
      simp only [Pi.single_apply,Pi.smul_apply,smul_eq_mul,hw]
      split <;> simp
    rw [eq]
    exact Submodule.smul_mem _ w (cofs_low hm hn i)
  have e : v=∑ i,Pi.single i (v i) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => single i
end
end SmithJet
