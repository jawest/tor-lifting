import TSControls
open PowerSeries Matrix SmithJet
namespace TwoStep
noncomputable section
variable {k : Type} [Field k]
def rowA (k : Type) [Field k] : Matrix (Fin 1) (Fin 3) k⟦X⟧ := !![X^3,X^3,X^2]
def pairB (k : Type) [Field k] : Matrix (Fin 3) (Fin 2) k⟦X⟧ :=
  !![X,0;X^2,X^3;-(X^2),0]
def movedA (k : Type) [Field k] : Matrix (Fin 1) (Fin 3) k⟦X⟧ := !![X^3-X^4,X^3,X^2]
def movedB (k : Type) [Field k] : Matrix (Fin 3) (Fin 2) k⟦X⟧ :=
  !![X,0;X^2,X^3;-(X^2),-(X^4)]

theorem joint_arc : Arc 4 (rowA k) (pairB k) := by
  refine ⟨movedA k,movedB k,?_,?_,?_⟩
  · intro i j
    fin_cases i; fin_cases j <;> simp [movedA,rowA,sub_right_comm]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [movedB,pairB]
  · apply Matrix.ext; intro i j
    fin_cases i; fin_cases j <;>
      simp [movedA,movedB,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem raw :
    (rowA k * pairB k) 0 0 = X^5 ∧ (rowA k * pairB k) 0 1 = X^6 := by
  constructor <;> simp [rowA,pairB,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem no_more (n : ℕ) : ¬ (X:k⟦X⟧)^(n+1) ∣ X^n := by
  simpa using (not_congr (sharp (k:=k) (n:=n+1) (a:=n) (u:=1) (by simp))).mpr
    (Nat.not_succ_le_self n)

theorem hold_B (A' : Matrix (Fin 1) (Fin 3) k⟦X⟧) (h : Near 4 A' (rowA k)) :
    ¬ High 7 (A' * pairB k) := by
  intro big
  have diff : X^7 ∣ (A'*pairB k) 0 1 - (rowA k * pairB k) 0 1 := by
    rw [←Matrix.sub_apply, ← Matrix.sub_mul]
    have eq : ((A'-rowA k) * pairB k) 0 1 = (A' 0 1 - rowA k 0 1)*X^3 := by
      simp [pairB,Matrix.mul_apply,Fin.sum_univ_succ]
    rw [eq,show 7=4+3 by rfl,pow_add]
    exact mul_dvd_mul (h 0 1) (dvd_refl _)
  rw [(raw (k:=k)).2] at diff
  exact no_more 6 ((dvd_sub_right (big 0 1)).mp diff)

theorem hold_A (B' : Matrix (Fin 3) (Fin 2) k⟦X⟧) (h : Near 4 B' (pairB k)) :
    ¬ High 6 (rowA k * B') := by
  intro big
  have diff : X^6 ∣ (rowA k*B') 0 0 - (rowA k * pairB k) 0 0 := by
    rw [← Matrix.sub_apply, ← Matrix.mul_sub, Matrix.mul_apply,show 6=2+4 by rfl,pow_add]
    apply Finset.dvd_sum
    intro i _
    refine mul_dvd_mul ?_ (h i 0)
    fin_cases i <;> simp [rowA,pow_dvd_pow (X:k⟦X⟧) (show 2≤3 by decide)]
  rw [(raw (k:=k)).1] at diff
  exact no_more 5 ((dvd_sub_right (big 0 0)).mp diff)

end
end TwoStep
