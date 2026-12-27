import TSControls
import RSExtreme
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable (k : Type) [Field k]

def fork (a : ℕ) : Sq k := !![X^(a+1),0; X^(a+1), -X^(a+2)]
def trunk (a : ℕ) : Mat 2 1 k⟦X⟧ := !![0; X^(a+2)]
def gap (A : Sq k) : Mat 1 2 k⟦X⟧ := Matrix.of (fun _ j => A 0 j - A 1 j)

theorem branch (a : ℕ) :
    (∀ i : Fin 2, Arc (a+3) ((fork k a).submatrix (fun _ : Fin 1 => i) id) (trunk k a)) ∧
    (fork k a * trunk k a) 1 0 = -X^(2*(a+2)) ∧
    Lift (a+3) (2*(a+2)) (fork k a) (trunk k a) ∧
    ¬ Lift (a+3) (2*(a+2)+1) (fork k a) (trunk k a) := by
  have val : (fork k a * trunk k a) 1 0 = -X^(2*(a+2)) := by
    simp [fork,trunk,Matrix.mul_apply,Fin.sum_univ_two,two_mul,pow_add]
  refine ⟨?_,val,⟨fork k a,trunk k a,fun i j => by simp,fun i j => by simp,?_⟩,?_⟩
  · intro i
    refine ⟨(fork k a).submatrix (fun _ : Fin 1 => i) id,
      (if i=0 then trunk k a else !![X^(a+3);X^(a+2)]),fun j l => by simp,?_,?_⟩
    · intro j l;fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [trunk]
    apply Matrix.ext; intro j l; fin_cases i <;> fin_cases l <;>
      simp [fork,trunk,Matrix.mul_apply,Fin.sum_univ_two, pow_add]
    ring
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [fork,trunk,Matrix.mul_apply,Fin.sum_univ_two,two_mul,pow_add]
  intro h
  have p : Lift (a+3) (2*(a+2)+1) (gap k (fork k a)) (trunk k a) := by
    obtain ⟨A,B,l,r,e⟩ := h
    refine ⟨gap k A,B,?_,r,?_⟩
    · intro i j
      change X^(a+3) ∣ A 0 j - A 1 j - ((fork k a) 0 j - (fork k a) 1 j)
      rw [sub_sub_sub_comm]
      exact dvd_sub (l 0 j) (l 1 j)
    intro i j
    simpa only [gap,Matrix.mul_apply,Matrix.of_apply,sub_mul,Finset.sum_sub_distrib] using
      dvd_sub (e 0 j) (e 1 j)
  have ga : High (a+2) (gap k (fork k a)) := by
    intro i j;fin_cases j <;> simp [gap,fork]
  have gb : High (a+2) (trunk k a) := by
    intro i j;fin_cases i <;> fin_cases j <;> simp [trunk]
  have m := rigid ga gb (by omega) (by omega) p 0 0
  have bad := (SmithJet.sharp (k:=k) (n:=2*(a+2)+1) (a:=2*(a+2)) (u:=1) (by simp)).mp
    (by simpa [gap,fork,trunk,Matrix.mul_apply,Fin.sum_univ_two,two_mul,pow_add] using m)
  omega

theorem rank_fork (A : Mat 1 2 k⟦X⟧) (B : Sq k)
    (b : Near 2 B ((X:k⟦X⟧) • (1 : Sq k))) (eq : A*B = 0) : Minors 0 1 A := by
  have full : ¬Minors 0 2 B := by
    intro h
    have bd := (RankSeq.barrier (a:=1) (M:=3) (1 : Sq k) id id rfl B
      (by simpa using b)).mp (dvd_trans (dvd_zero _) (h id id))
    omega
  by_contra bad
  have := RankSeq.capacity A B eq bad full
  omega
end
end QuiverJet
