import SLArc
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
open PowerSeries Matrix
namespace Slope
noncomputable section
variable {k J I : Type} [Field k] {N M : ℕ} {R : J → I → Prop}
abbrev Row (k : Type) [Field k] := Matrix (Fin 1) (Fin 2) k⟦X⟧
abbrev Col (k : Type) [Field k] := Matrix (Fin 2) (Fin 1) k⟦X⟧

def samples (A : J → Row k) (B : I → Col k) : J ⊕ I → Point k
  | .inl j => (A j 0 1,-A j 0 0)
  | .inr i => (B i 0 0,B i 1 0)

def graph (R : J → I → Prop) : J ⊕ I → J ⊕ I → Prop
  | .inl j, .inr i => R j i
  | _, _ => False

def Joint (N : ℕ) (R : J → I → Prop) (A : J → Row k) (B : I → Col k) (x : k⟦X⟧) :=
  ∃ (F : J → Row k) (U : I → Col k),
    (∀ j l t, X^N ∣ F j l t - A j l t) ∧ (∀ i l t, X^N ∣ U i l t - B i l t) ∧
    ∀ j i, R j i → ∀ l t, x ∣ (F j * U i) l t

variable {A : J → Row k} {B : I → Col k}

theorem orientation (A : J → Row k) (B : I → Col k) (j : J) (i : I) :
    (A j * B i) 0 0 = wedge (samples A B (.inl j)) (samples A B (.inr i)) := by
  simp [Matrix.mul_apply,Fin.sum_univ_two,samples,wedge,add_comm]

theorem transport {x : k⟦X⟧} :
    Joint N R A B x ↔ Lift N (graph R) (samples A B) x := by
  constructor
  · rintro ⟨F,U,f,u,p⟩
    refine ⟨samples F U,?_,?_⟩
    · rintro (j|i)
      · refine ⟨f j 0 1,?_⟩
        simpa [samples,sub_eq_add_neg,add_comm] using dvd_neg.mpr (f j 0 0)
      exact ⟨u i 0 0,u i 1 0⟩
    rintro (j|i) (s|t) h
    · exact False.elim h
    · rw [←orientation]; exact p j t h 0 0
    · exact False.elim h
    exact False.elim h
  rintro ⟨D,d,z⟩
  let F : J → Row k := fun j => !![-(D (.inl j)).2,(D (.inl j)).1]
  let U : I → Col k := fun i => !![(D (.inr i)).1;(D (.inr i)).2]
  refine ⟨F,U,?_,?_,?_⟩
  · intro j l t
    fin_cases l;fin_cases t
    · simpa [samples,F,sub_eq_add_neg,add_comm] using dvd_neg.mpr (d (.inl j)).2
    exact (d (.inl j)).1
  · intro i l t
    fin_cases t;fin_cases l
    · exact (d (.inr i)).1
    exact (d (.inr i)).2
  intro j i h l t
  fin_cases l;fin_cases t
  simpa [wedge,F,U,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg,add_comm]
    using z (.inl j) (.inr i) h

theorem matrix_rule {p : J ⊕ I → Data k} (repr : Pres N (samples A B) p) :
    Joint N R A B (X^M) ↔ Minimax N M (graph R) (weight p) (code p) :=
  transport.trans (finite repr)

theorem matrix_arc {p : J ⊕ I → Data k} (repr : Pres N (samples A B) p) :
    Joint N R A B 0 ↔ ¬ ∃ m, Cost N (graph R) p m :=
  transport.trans (arc_iff repr)
end
end Slope
