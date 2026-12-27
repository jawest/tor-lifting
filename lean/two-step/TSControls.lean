import TSLift
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
open PowerSeries Matrix SmithJet
namespace TwoStep
noncomputable section
variable {k : Type} [Field k] {m n l : Type} [Fintype n] {N a M : ℕ}

theorem rigid {A : Matrix m n k⟦X⟧} {B : Matrix n l k⟦X⟧} (hA : High a A) (hB : High a B)
    (le : a ≤ N) (bound : M ≤ N + a) (h : Lift N M A B) : High M (A*B) := by
  obtain ⟨C,D,c,d,e⟩ := h
  obtain ⟨U,rfl⟩ := as_sub d
  obtain ⟨V,rfl⟩ := as_sub c
  obtain ⟨P,rfl⟩ := (factor _).mp hA
  obtain ⟨Q,rfl⟩ := (factor _).mp hB
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul] at e
  intro i j
  have ev := e i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at ev ⊢
  have fst (x : k⟦X⟧) : X^M ∣ X^a*(X^N*x) := by
    rw [←mul_assoc,←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have snd (x : k⟦X⟧) : X^M ∣ X^N*(X^a*x) := by
    rw [←mul_assoc,←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ bound) _
  have third (x : k⟦X⟧) : X^M ∣ X^N*(X^N*x) := by
    rw [←mul_assoc,←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  simp only [mul_sub] at ev
  exact (dvd_sub_left (fst ((V*Q) i j))).mp ((dvd_sub_left
    (dvd_sub (snd ((P*U) i j)) (third ((V*U) i j)))).mp ev)

abbrev Sq (k : Type) [Field k] := Matrix (Fin 2) (Fin 2) k⟦X⟧
def diagA (k : Type) [Field k] (a : ℕ) : Sq k := !![X^a,0;0,0]
def armB (k : Type) [Field k] (a e : ℕ) : Sq k := !![X^(a+e),0;X^a,0]
def shear (u : k⟦X⟧) : Sq k := !![1,u;0,1]

theorem sameSmith (a e : ℕ) : shear (X^e) * !![0,0;X^a,0] = armB k a e ∧
    shear (X^e) * shear (-(X:k⟦X⟧)^e) = 1 ∧
    shear (-(X:k⟦X⟧)^e) * shear (X^e) = 1 := by
  refine ⟨?_,?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [armB,shear,Matrix.mul_apply,Fin.sum_univ_two,pow_add,mul_comm,Matrix.one_apply]

theorem height (a e M : ℕ) : High M (diagA k a * armB k a e) ↔ M ≤ 2*a+e := by
  have p : (X:k⟦X⟧)^M ∣ X^a*X^(a+e) ↔ M ≤ 2*a+e := by
    rw [←pow_add,show a+(a+e)=2*a+e by omega]
    simpa using (sharp (k:=k) (n:=M) (a:=2*a+e) (u:=1) (by simp))
  constructor
  · intro h
    apply p.mp
    simpa [diagA,armB,Matrix.mul_apply,Fin.sum_univ_two] using h 0 0
  intro h i j
  fin_cases i <;> fin_cases j <;>
    simp [diagA,armB,Matrix.mul_apply,Fin.sum_univ_two,p.mpr h]

theorem failure (a e N : ℕ) (small : a ≤ N) (jet : N ≤ 2*a+e) (vis : a+e<N) :
    High N (diagA k a * armB k a e) ∧ Lift N (2*a+e) (diagA k a) (armB k a e) ∧
      ¬ Lift N (2*a+e+1) (diagA k a) (armB k a e) := by
  refine ⟨(height _ _ _).mpr jet,⟨_,_,fun i j => by simp,fun i j => by simp,
    (height _ _ _).mpr le_rfl⟩,?_⟩
  intro h
  have hA : High a (diagA k a) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [diagA]
  have hB : High a (armB k a e) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [armB,pow_add]
  have bad := (height _ _ _).mp (rigid hA hB small (by omega) h)
  omega

theorem success (a e N : ℕ) (large : N ≤ a+e) : Arc N (diagA k a) (armB k a e) := by
  refine ⟨diagA k a,!![0,0;X^a,0],fun i j => by simp,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [armB,pow_dvd_pow (X:k⟦X⟧) large]
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [diagA,Matrix.mul_apply,Fin.sum_univ_two]
end
end TwoStep
