import RSExact
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace RankSeq
noncomputable section
variable {m n a r M : ℕ} {k : Type} [Field k]

theorem scalar_minors (A : Mat m n k⟦X⟧) (a r : ℕ) :
    Minors (X^(r*a)) r ((X:k⟦X⟧)^a • A) := by
  intro I J
  change _ ∣ ((X:k⟦X⟧)^a • A.submatrix I J).det
  rw [det_smul,Fintype.card_fin,← pow_mul,mul_comm a]
  exact dvd_mul_right _ _

/-- Every tail keeps this minor at order exactly r*a. -/
theorem barrier (A : Mat m n k⟦X⟧)
    (I : Fin r → Fin m) (J : Fin r → Fin n) (unit : A.submatrix I J = 1)
    (C : Mat m n k⟦X⟧) (near : Near (a+1) C ((X:k⟦X⟧)^a • A)) :
    X^M ∣ (C.submatrix I J).det ↔ M ≤ r*a := by
  obtain ⟨D,rfl⟩ := as_sub near
  let E := (1 : Mat r r k⟦X⟧) - (X:k⟦X⟧) • D.submatrix I J
  have iden : (((X:k⟦X⟧)^a • A - (X:k⟦X⟧)^(a+1) • D).submatrix I J) =
      (X:k⟦X⟧)^a • E := by
    change (X:k⟦X⟧)^a • A.submatrix I J - (X:k⟦X⟧)^(a+1) • D.submatrix I J = _
    unfold E
    rw [unit,smul_sub,←MulAction.mul_smul,pow_succ]
  have fix : (constantCoeff k).mapMatrix E = 1 := by
    apply Matrix.ext
    intro i j
    simp [E,Matrix.one_apply,apply_ite]
  have he : constantCoeff k E.det = 1 := by rw [RingHom.map_det,fix,det_one]
  rw [iden,det_smul,Fintype.card_fin,←pow_mul,mul_comm a,SmithJet.sharp he]

def P (k : Type) [Field k] : Mat 3 4 k⟦X⟧ := !![1,0,0,1;0,1,0,0;0,0,1,0]
def Q (k : Type) [Field k] : Mat 3 4 k⟦X⟧ := !![1+X,0,0,1;0,1,0,0;0,0,1,0]
def arm (k : Type) [Field k] : Mat 4 1 k⟦X⟧ := !![-X;0;0;X+X^2]

theorem signed (k : Type) [Field k] :
    let A := (X:k⟦X⟧)^3 • P k
    let B := arm k
    let D := (X:k⟦X⟧)^3 • Q k
    (A * B) 0 0 = X^5 ∧ Near 4 D A ∧ D * B = 0 ∧
    Minors (X^9) 3 D ∧ Minors 0 2 B ∧
    (∀ C, Near 4 C A → ¬ Minors (X^10) 3 C) := by
  intro A B D
  refine ⟨?_,?_,?_,scalar_minors _ 3 3,?_,?_⟩
  · simp [A,B,P,arm,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A,D,P,Q]
    rw [show (X:k⟦X⟧)^3*(1+X)-X^3 = X^4 by ring]
  · rw [show D = (X:k⟦X⟧)^3 • Q k from rfl, Matrix.smul_mul]
    have z : Q k * B = 0 := by
      apply Matrix.ext
      intro i j; fin_cases j; fin_cases i <;>
        simp [Q,B,arm,Matrix.mul_apply,Fin.sum_univ_succ]
      ring
    rw [z,smul_zero]
  · apply from_inj
    intro I J _ j
    have c := Fintype.card_le_of_injective J j
    simp at c
  · intro C near h
    let J : Fin 3 → Fin 4 := Fin.castSucc
    have sq : (P k).submatrix id J = 1 := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> rfl
    have z : 10 ≤ 3*3 := (barrier (a:=3) (P k) id J sq C near).mp (h _ _)
    omega
end
end RankSeq
