import RSHorizon
import Mathlib.LinearAlgebra.Matrix.Adjugate
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace RankSeq
noncomputable section
variable {k : Type} [Field k] {m n p a b : ℕ} {R : Type} [CommRing R] [IsDomain R]

/-- Generic rank over the fraction field expressed with minors over the original domain. -/
def ExactRank (a : ℕ) (A : Mat m n R) := Minors 0 (a+1) A ∧ ¬ Minors 0 a A

omit [IsDomain R] in
theorem witness (A : Mat m n R) (h : ¬Minors 0 a A) :
    ∃ I : Fin a → Fin m, ∃ J : Fin a → Fin n,
      Function.Injective I ∧ Function.Injective J ∧ (A.submatrix I J).det ≠ 0 := by
  by_contra! bad
  exact h (from_inj fun I J i j => zero_dvd_iff.mpr (bad I J i j))

theorem meet (I : Fin a → Fin n) (J : Fin b → Fin n)
    (i : Function.Injective I) (j : Function.Injective J) (lt : n < a+b) :
    ∃ u v, I u = J v := by
  by_contra! bad
  have inj : Function.Injective (Sum.elim I J) := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (i h)
    · exact (bad x y h).elim
    · exact (bad y x h.symm).elim
    · exact congrArg Sum.inr (j h)
  have := Fintype.card_le_of_injective _ inj
  simp at this
  omega

theorem capacity (A : Mat m n R) (B : Mat n p R)
    (h : A*B = 0) (ha : ¬Minors 0 a A) (hb : ¬Minors 0 b B) : a+b ≤ n := by
  by_contra! lt
  obtain ⟨J,K,j,_,d⟩ := witness B hb
  let D := B.submatrix J K
  let C : Mat n b R := B.submatrix id K
  let P : Mat b n R := (1 : Mat n n R).submatrix J id
  let Z : Mat n n R := D.det • (1 : Mat n n R) - C * D.adjugate * P
  have eq : A*C = 0 := by
    apply Matrix.ext;intro i l
    exact congrArg (fun M => M i (K l)) h
  have AZ : A*Z = D.det • A := by
    unfold Z
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      ←Matrix.mul_assoc A,←Matrix.mul_assoc A,eq,Matrix.zero_mul,Matrix.zero_mul,sub_zero]
  have rows (v : Fin b) (l : Fin n) : Z (J v) l = 0 := by
    change (D.det • (1 : Mat n n R)) (J v) l - (D * D.adjugate * P) v l = 0
    rw [Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
    exact sub_self _
  have small : Minors 0 a Z := by
    apply from_inj
    intro I L inj _
    obtain ⟨u,v,e⟩ := meet I J inj j lt
    rw [zero_dvd_iff]
    exact det_eq_zero_of_row_eq_zero u (fun l => by rw [submatrix_apply,e,rows])
  obtain ⟨I,L,_,_,ne⟩ := witness A ha
  have z := (small.left A) I L
  rw [AZ,zero_dvd_iff] at z
  change (D.det • A.submatrix I L).det = 0 at z
  rw [det_smul] at z
  exact (mul_ne_zero (pow_ne_zero _ d) ne) z
end
end RankSeq
