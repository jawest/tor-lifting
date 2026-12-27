import TSControls
open PowerSeries Matrix SmithJet TwoStep
namespace ManyStep
noncomputable section
variable {k : Type} [Field k]
def left (k : Type) [Field k] : Matrix (Fin 1) (Fin 2) k⟦X⟧ := !![X,-(X^2)]
def right (k : Type) [Field k] : Matrix (Fin 2) (Fin 1) k⟦X⟧ := !![X^2;-X]
def initial (k : Type) [Field k] : Sq k := !![X^3,0;X^2,X^3]
def joint (k : Type) [Field k] : Sq k := !![X^3,X^4;X^2,X^3]
def favorLeft (k : Type) [Field k] : Sq k := !![X^3+X^5,X^4;X^2+X^4,X^3]
def favorRight (k : Type) [Field k] : Sq k := !![X^3,X^4;X^2+X^4,X^3+X^5]

theorem four (k : Type) [Field k] :
    (left k * initial k) 0 1 = -(X^5) ∧ (initial k * right k) 0 0 = X^5 ∧
    Near 4 (favorLeft k) (initial k) ∧ Near 4 (favorRight k) (initial k) ∧
    left k * favorLeft k = 0 ∧ favorRight k * right k = 0 ∧
    (favorLeft k * right k) 1 0 = X^6 ∧ (left k * favorRight k) 0 0 = -(X^6) ∧
    Near 4 (joint k) (initial k) ∧ left k * joint k = 0 ∧ joint k * right k = 0 := by
  have p := pow_dvd_pow (X:k⟦X⟧) (show 4≤5 by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [left,initial,Matrix.mul_apply,Fin.sum_univ_two]; ring
  · simp [right,initial,Matrix.mul_apply,Fin.sum_univ_two]; ring
  · intro i j; fin_cases i <;> fin_cases j <;> simp [initial,favorLeft,p]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [initial,favorRight,p]
  · apply Matrix.ext; intro i j; fin_cases i; fin_cases j <;>
      simp [left,favorLeft,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  · apply Matrix.ext; intro i j; fin_cases j; fin_cases i <;>
      simp [right,favorRight,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  · simp [right,favorLeft,Matrix.mul_apply,Fin.sum_univ_two]; ring
  · simp [left,favorRight,Matrix.mul_apply,Fin.sum_univ_two]; ring
  · intro i j; fin_cases i <;> fin_cases j <;> simp [initial,joint]
  · apply Matrix.ext; intro i j; fin_cases i; fin_cases j <;>
      simp [left,joint,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  · apply Matrix.ext; intro i j; fin_cases j; fin_cases i <;>
      simp [right,joint,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
end
end ManyStep
