import SLMatrix
open PowerSeries Matrix
namespace Slope
open scoped Classical
noncomputable section
variable {k J I : Type} [Field k] {N M : ℕ} {R : J → I → Prop}
variable {A : J → Row k} {B : I → Col k}

def rows (a : J ⊕ I → ℕ) (u b : J ⊕ I → k⟦X⟧) (j : J) : Row k :=
  !![-(X^(a (.inl j))*u (.inl j)*b (.inl j)),X^(a (.inl j))*u (.inl j)]
def cols (a : J ⊕ I → ℕ) (u b : J ⊕ I → k⟦X⟧) (i : I) : Col k :=
  !![X^(a (.inr i))*u (.inr i);X^(a (.inr i))*u (.inr i)*b (.inr i)]

def stream {L : Type} (b : L → k⟦X⟧) (i : L) (d : ℕ) := coeff k d (b i)

theorem chart (a : J ⊕ I → ℕ) (u b : J ⊕ I → k⟦X⟧) (unit : ∀ i, IsUnit (u i)) :
    Joint N R (rows a u b) (cols a u b) (X^M) ↔
      Minimax N M (graph R) a (stream b) := by
  let p : J ⊕ I → Data k := fun i => ⟨a i,false,u i,unit i,b i,by simp⟩
  have repr : Pres N (samples (rows a u b) (cols a u b)) p := by
    rintro (j|i) <;> simp [samples,Close,rows,cols,Data.pt,vec,p]
  rw [matrix_rule repr,minimax_iff,minimax_iff]
  simp only [Consistent,Conflict,code,Data.dig,weight,p,stream,ne_eq,Prod.mk.injEq,true_and]
  rfl

theorem matrix_last {p : J ⊕ I → Data k} (repr : Pres N (samples A B) p)
    (h : ∃ m, Cost N (graph R) p m) :
    Joint N R A B (X^M) ↔ M ≤ Nat.find h := transport.trans (last repr h)

theorem matrix_horizon (N : ℕ) (R : J → I → Prop) (A : J → Row k) (B : I → Col k) :
    Joint N R A B 0 ↔ Joint N R A B (X^(3*N-2)) := by
  rw [transport,transport,horizon N (graph R)]

theorem matrix_up (N M : ℕ) (hi : 3*N-2 ≤ M) (R : J → I → Prop)
    (A : J → Row k) (B : I → Col k) :
    Joint N R A B (X^M) → Joint N R A B 0 := by
  rw [matrix_horizon]
  rintro ⟨F,U,n,h,g⟩
  exact ⟨F,U,n,h,fun j i r l t => (pow_dvd_pow _ hi).trans (g j i r l t)⟩
end
end Slope
