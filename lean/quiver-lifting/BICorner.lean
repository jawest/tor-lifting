import BIAnchor
open PowerSeries Matrix TwoStep
namespace Selected
noncomputable section
variable {k : Type} [Field k] {m n l t u : Type} [Fintype n] {N M : ℕ}

def Corner (N : ℕ) (F : Matrix m n k⟦X⟧) (G : Matrix l n k⟦X⟧)
    (U : Matrix n t k⟦X⟧) (V : Matrix n u k⟦X⟧) (x : k⟦X⟧) :=
  ∃ f g a b, Near N f F ∧ Near N g G ∧ Near N a U ∧ Near N b V ∧
    (∀ i j, x ∣ (f*a) i j) ∧ (∀ i j, x ∣ (g*a) i j) ∧ (∀ i j, x ∣ (f*b) i j)

theorem near_more {s : ℕ} {A B : Matrix m l k⟦X⟧} (h : Near s A B) (le : N ≤ s) :
    Near N A B := fun i j => dvd_trans (pow_dvd_pow _ le) (h i j)

theorem near_join {A B C : Matrix m l k⟦X⟧} (h : Near N A B) (g : Near N B C) :
    Near N A C :=
  (near_iff _ _).mpr (((near_iff _ _).mp h).trans ((near_iff _ _).mp g))

theorem near_high {A B : Matrix m n k⟦X⟧} {C : Matrix n l k⟦X⟧}
    (h : Near N A B) (g : High N (B*C)) : High N (A*C) := by
  rw [high_iff,red_mul,(near_iff _ _).mp h,← red_mul]
  exact (high_iff _).mp g

variable [Fintype m] [Fintype l]
/-- The third product is kept exact while repairing the final pair.
The missing fourth product is never required. -/
theorem corner_limit (F : Matrix m n k⟦X⟧) (G : Matrix l n k⟦X⟧)
    (U : Matrix n t k⟦X⟧) (V : Matrix n u k⟦X⟧) (high : 3*N-2 ≤ M) :
    Corner N F G U V 0 ↔ Corner N F G U V (X^M) := by
  classical
  constructor
  · rintro ⟨f,g,a,b,w,x,y,z,j,k,h⟩
    exact ⟨f,g,a,b,w,x,y,z,fun s t => dvd_trans (dvd_zero _) (j s t),
      fun s t => dvd_trans (dvd_zero _) (k s t),fun s t => dvd_trans (dvd_zero _) (h s t)⟩
  rintro ⟨f,g,a,b,w,x,y,z,fa,ga,fb⟩
  let C : Matrix (m ⊕ l) n k⟦X⟧ := Matrix.of (Sum.elim f g)
  have big : High (2*N-1+N-1) (C*a) := by
    rintro (i|i) j
    · exact (pow_dvd_pow _ (show 2*N-1+N-1 ≤ M by omega)).trans (fa i j)
    exact (pow_dvd_pow _ (show 2*N-1+N-1 ≤ M by omega)).trans (ga i j)
  obtain ⟨D,a',cd,da,h,_,_⟩ := anchored (N:=2*N-1) (H:=N)
    (0 : Matrix n t k⟦X⟧) Finset.univ C a (Matrix.mul_zero _) (by simp) big
  let f' := D.submatrix Sum.inl id
  let g' := D.submatrix Sum.inr id
  have ff : Near (2*N-1) f' f := fun i j => cd (.inl i) j
  have gg : Near (2*N-1) g' g := fun i j => cd (.inr i) j
  have hf : f'*a'=0 := Matrix.ext fun i j => congrArg (fun E => E (.inl i) j) h
  have hg : g'*a'=0 := Matrix.ext fun i j => congrArg (fun E => E (.inr i) j) h
  have keep : High (N+N-1) (f'*b) := near_high (near_more ff (by omega))
    (fun i j => (pow_dvd_pow _ (by omega)).trans (fb i j))
  obtain ⟨f'',b',cf,cb,kb,_,ka⟩ := anchored (N:=N) (H:=N)
    a' Finset.univ f' b hf (by simp) keep
  exact ⟨f'',g',a',b',near_join cf (near_join (near_more ff (by omega)) w),
    near_join (near_more gg (by omega)) x,near_join da y,near_join cb z,
    fun i j => by rw [ka];simp,fun i j => by rw [hg];simp,fun i j => by rw [kb];simp⟩
end
end Selected
