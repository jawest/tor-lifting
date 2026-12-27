import MSSplice
open PowerSeries Matrix SmithJet TwoStep
namespace ManyStep
noncomputable section

/-- Arrows point towards decreasing indices. Pad by dimension zero above a finite complex. -/
abbrev Seq (F : ℕ → Type) (R : Type) := (i : ℕ) → Matrix (F i) (F (i+1)) R
abbrev Pairs (F : ℕ → Type) (R : Type) := (i : ℕ) → Matrix (F i) (F (i+2)) R

variable {k : Type} [Field k] {F : ℕ → Type} [∀ i, Fintype (F i)] {N M : ℕ}

def Through (N M : ℕ) (A : Seq F k⟦X⟧) : Prop :=
  ∃ D : Seq F k⟦X⟧, (∀ i, Near N (D i) (A i)) ∧ ∀ i, High M (D i * D (i+1))

def Formal (N : ℕ) (A : Seq F k⟦X⟧) : Prop :=
  ∃ D : Seq F k⟦X⟧, (∀ i, Near N (D i) (A i)) ∧ ∀ i, D i * D (i+1) = 0

theorem assemble (A : Seq F k⟦X⟧)
    (good : ∀ i, Matrix (F i) (F (i+2)) k⟦X⟧ → Prop)
    (stable : ∀ i (B : Matrix (F i) (F (i+2)) k⟦X⟧)
      (P : Matrix (F i) (F i) k⟦X⟧) (Q : Matrix (F (i+2)) (F (i+2)) k⟦X⟧),
      good i B → good i (P*B*Q))
    (h : ∀ i, ∃ L R, Near N L (A i) ∧ Near N R (A (i+1)) ∧ good i (L*R)) :
    ∃ D : Seq F k⟦X⟧, (∀ i, Near N (D i) (A i)) ∧ ∀ i, good i (D i * D (i+1)) := by
  classical
  choose L R hL hR ok using h
  choose P Q eqn keep using fun i => splice (R i) (L (i+1))
    (((near_iff _ _).mp (hL (i+1))).trans ((near_iff _ _).mp (hR i)).symm)
  let U : (i : ℕ) → Matrix (F i) (F i) k⟦X⟧
    | 0 => 1
    | i+1 => P i
  refine ⟨fun i => U i * L i,?_,?_⟩
  · intro i
    cases i with
    | zero => simpa [U] using hL 0
    | succ i => exact (near_iff _ _).mpr ((keep i).trans ((near_iff _ _).mp (hL (i+1))))
  · intro i
    change good i ((U i * L i) * (P i * L (i+1)))
    rw [eqn, ← Matrix.mul_assoc,Matrix.mul_assoc (U i)]
    exact stable i _ _ _ (ok i)

theorem through_iff (A : Seq F k⟦X⟧) :
    Through N M A ↔ ∀ i, Lift N M (A i) (A (i+1)) := by
  constructor
  · rintro ⟨D,h,g⟩ i
    exact ⟨_,_,h i,h (i+1),g i⟩
  apply assemble A (fun _ B => High M B)
  intro i B P Q g
  rw [high_iff,red_mul,red_mul,(high_iff _).mp g,Matrix.mul_zero,Matrix.zero_mul]

theorem formal_iff (A : Seq F k⟦X⟧) :
    Formal N A ↔ ∀ i, Arc N (A i) (A (i+1)) := by
  constructor
  · rintro ⟨D,h,g⟩ i
    exact ⟨_,_,h i,h (i+1),g i⟩
  apply assemble A (fun _ B => B = 0)
  intro i B P Q g
  rw [g,Matrix.mul_zero,Matrix.zero_mul]

theorem horizon (A : Seq F k⟦X⟧) (high : 2*N-1 ≤ M) :
    Formal N A ↔ Through N M A := by
  rw [formal_iff,through_iff]
  exact forall_congr' fun _ => arc_iff high

theorem least_failure (A : Seq F k⟦X⟧) :
    (Through N M A ∧ ¬ Through N (M+1) A) ↔
      (∀ i, Lift N M (A i) (A (i+1))) ∧ (∃ i, ¬ Lift N (M+1) (A i) (A (i+1))) := by
  rw [through_iff,through_iff,not_forall]
end
end ManyStep
