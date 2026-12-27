import BIBarrier
open PowerSeries Matrix TwoStep
namespace Selected
noncomputable section
variable (k : Type) [Field k] {a b c N M : ℕ}

def midF (a : ℕ) : Line k := !![X^a,0]
def tipG (c : ℕ) : Line k := !![1,-X^c]
def midU (b : ℕ) : Vec k := !![0;X^b]
def tipV : Vec k := !![0;1]

/-- The two maximal complete subgraphs each lift to arcs. Their overlap
can force a finite obstruction of order a+b+c. -/
theorem trap (ha : a<N) (hb : b<N) (hc : c<N) (fa : N ≤ a+c) (ub : N ≤ b+c) :
    Arc N (midF k a) !![0,0;X^b,1] ∧
    Arc N !![X^a,0;1,-X^c] (midU k b) ∧
    (tipG k c * tipV k) 0 0 = -X^c ∧
    (∀ M, Corner N (midF k a) (tipG k c) (midU k b) (tipV k) (X^M) ↔ M ≤ a+b+c) := by
  let u : Vec k := !![X^(b+c);X^b]
  have u0 : Near N u (midU k b) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u,midU,pow_dvd_pow (X:k⟦X⟧) ub]
  have z : (tipG k c * tipV k) 0 0 = -X^c := by
    simp [tipG,tipV,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨?_,?_,z,?_⟩
  · refine ⟨midF k a,!![0,0;X^b,1],fun i j => by simp,fun i j => by simp,?_⟩
    apply Matrix.ext;intro i j;fin_cases i; fin_cases j <;>
      simp [midF,Matrix.mul_apply,Fin.sum_univ_two]
  · refine ⟨!![X^a,-X^(a+c);1,-X^c],u,?_,u0,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [pow_dvd_pow (X:k⟦X⟧) fa]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,u,pow_add] <;> ring
  intro M
  refine ⟨obstruction ha hb hc rfl rfl z,?_⟩
  intro le
  refine ⟨midF k a,tipG k c,u,tipV k,fun i j => by simp,fun i j => by simp,
    u0,fun i j => by simp,?_,?_,?_⟩
  · intro i j;fin_cases i;fin_cases j
    simpa [Matrix.mul_apply,Fin.sum_univ_two,midF,u,pow_add,mul_assoc] using
      pow_dvd_pow (X:k⟦X⟧) le
  · intro i j;fin_cases i;fin_cases j
    simp [Matrix.mul_apply,Fin.sum_univ_two,tipG,u,pow_add,mul_comm]
  intro i j;fin_cases i;fin_cases j
  simp [midF,tipV,Matrix.mul_apply,Fin.sum_univ_two]

theorem sharp_corner (N M : ℕ) (pos : 1 ≤ N) (le : N ≤ M) :
    (∀ (F G : Line k) (U V : Vec k),
      Corner N F G U V (X^M) → Corner N F G U V 0) ↔ 3*N-2 ≤ M := by
  refine ⟨?_,fun h F G U V => (corner_limit F G U V h).mpr⟩
  intro h
  by_contra! low
  have ht := (trap k (a:=N-1) (b:=N-1) (c:=N-1) (N:=N)
    (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2
  have arc := h _ _ _ _ ((ht M).mpr (by omega))
  have x := (ht (3*N-2)).mp ((corner_limit _ _ _ _ (by omega)).mp arc)
  omega
end
end Selected
