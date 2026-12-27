import TSInvariant
open PowerSeries Matrix SmithJet
namespace TwoStep
noncomputable section
variable {k : Type} [Field k] {m n l : Type} [Fintype n] {N d : ℕ}
variable {a : Matrix m n (ModT k N)} {b : Matrix n l (ModT k N)}

/-- The curvature class defined entirely from the given truncated complex. -/
def Represents (a : Matrix m n (ModT k N)) (b : Matrix n l (ModT k N)) (c : Ob a b) :=
  ∃ (A : Matrix m n k⟦X⟧) (B : Matrix n l k⟦X⟧) (E : Matrix m l k⟦X⟧),
    red N A = a ∧ red N B = b ∧ A*B = (X:k⟦X⟧)^N • E ∧ (boundaries a b).mkQ (red N E) = c

theorem unique_obstruction [Fintype m] [Fintype l] (jet : a*b=0) : ∃! c, Represents a b c := by
  classical
  obtain ⟨A,rfl⟩ := red_surj a
  obtain ⟨B,rfl⟩ := red_surj b
  obtain ⟨E,e⟩ := (factor (A*B) (N:=N)).mp ((high_iff _).mpr (by rw [red_mul,jet]))
  refine ⟨_,⟨A,B,E,rfl,rfl,e,rfl⟩,?_⟩
  rintro _ ⟨C,D,L,c,h,u,rfl⟩
  have key := naturality u e 1 1 1 (by rw [Matrix.one_mul,Matrix.mul_one,c])
    (by rw [Matrix.one_mul,Matrix.mul_one,h])
  rw [h,Matrix.one_mul,Matrix.mul_one] at key
  exact key

def obstruction [Fintype m] [Fintype l] (jet : a*b=0) : Ob a b :=
  (unique_obstruction jet).exists.choose

theorem exact_detector [Fintype m] [Fintype l] (jet : a*b=0) (d : ℕ) :
    ((∃ (C : Matrix m n k⟦X⟧) (D : Matrix n l k⟦X⟧),
        red N C = a ∧ red N D = b ∧ C*D = 0) ↔ obstruction jet = 0) ∧
    ((∃ (C : Matrix m n k⟦X⟧) (D : Matrix n l k⟦X⟧),
        red N C = a ∧ red N D = b ∧ High (N+d) (C*D)) ↔
       ∃ W : Ob a b, obstruction jet = (cut N (X:k⟦X⟧))^min d N • W) := by
  have spec : Represents _ _ (obstruction jet) := (unique_obstruction jet).exists.choose_spec
  obtain ⟨A,B,E,rfl,rfl,e,key⟩ := spec
  rw [← key]
  constructor
  · simpa only [Arc,near_iff] using arc_iff_zero e
  · simpa only [Lift,near_iff,Depth] using detector e d

end
end TwoStep
