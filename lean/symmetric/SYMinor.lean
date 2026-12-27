import DRLift

namespace SmithJet.Sym
open Matrix Finset
noncomputable section
variable {R : Type} [CommRing R] {m n l r : ℕ} {x : R}
variable {A : Matrix (Fin m) (Fin n) R}

/-- All size r minors lie in (x), including the case x=0. -/
def Minors (x : R) (r : ℕ) (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (I : Fin r → Fin m) (J : Fin r → Fin n), x ∣ (A.submatrix I J).det

theorem from_inj
    (p : ∀ (I : Fin r → Fin m) (J : Fin r → Fin n), Function.Injective I →
      Function.Injective J → x ∣ (A.submatrix I J).det) : Minors x r A := by
  intro I J
  by_cases hi : Function.Injective I
  · by_cases hj : Function.Injective J
    · exact p I J hi hj
    unfold Function.Injective at hj
    push_neg at hj
    obtain ⟨i,j,e,ne⟩ := hj
    rw [det_zero_of_column_eq ne (by intro k;simp [e])]
    exact dvd_zero _
  unfold Function.Injective at hi
  push_neg at hi
  obtain ⟨i,j,e,ne⟩ := hi
  rw [det_zero_of_row_eq ne (by funext k;simp [e])]
  exact dvd_zero _

theorem Minors.transpose (h : Minors x r A) : Minors x r Aᵀ := by
  intro I J
  change x ∣ (A.submatrix J I)ᵀ.det
  rw [det_transpose]; exact h J I

theorem Minors.right (h : Minors x r A) (C : Matrix (Fin n) (Fin l) R) :
    Minors x r (A*C) := by
  intro I J
  simp only [det_apply',submatrix_apply,mul_apply,prod_univ_sum,mul_sum,
    Fintype.piFinset_univ,prod_mul_distrib,←mul_assoc]
  rw [sum_comm]
  apply dvd_sum
  intro K _
  rw [←sum_mul]
  apply dvd_mul_of_dvd_left
  simpa only [det_apply',submatrix_apply] using h I K

theorem Minors.left (h : Minors x r A) (C : Matrix (Fin l) (Fin m) R) :
    Minors x r (C*A) := by
  simpa only [transpose_mul,transpose_transpose] using (h.transpose.right Cᵀ).transpose

theorem Minors.undo {U : Matrix (Fin n) (Fin n) R} (h : Minors x r (A*U))
    {V : Matrix (Fin n) (Fin n) R} (e : U*V=1) : Minors x r A := by
  simpa only [Matrix.mul_assoc,e,Matrix.mul_one] using h.right V

theorem smithMinors {a : ℕ → ℕ} (asc : Monotone a) (t : R) (r m n : ℕ) :
    Minors (t^pref a r) r (smith m n t a) :=
  from_inj (fun I J _ h => minordiv asc I J h)
end
end SmithJet.Sym
