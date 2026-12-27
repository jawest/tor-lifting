import TSBase
open PowerSeries Matrix SmithJet
namespace TwoStep
noncomputable section
variable {k : Type} [Field k] {m n l : Type} [Fintype n] {N d : ℕ}
variable {R : Type} [CommRing R]

/-- Degree-two boundaries for Hom of two three-term complexes.
The outer maps are the last differential of the target and the first of the source. -/
def boundaries {n' : Type} [Fintype n'] (A : Matrix m n R) (B : Matrix n' l R) :
    Submodule R (Matrix m l R) where
  carrier := {E | ∃ U V, E = A*U + V*B}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨U,V,rfl⟩ ⟨P,Q,rfl⟩
    exact ⟨U+P,V+Q,by rw [Matrix.mul_add,Matrix.add_mul]; abel⟩
  smul_mem' := by
    rintro a _ ⟨U,V,rfl⟩
    exact ⟨a • U,a • V,by rw [smul_add,Matrix.mul_smul,Matrix.smul_mul]⟩

/-- H² of the ordinary endomorphism cochain complex when A*B=0. -/
abbrev Ob (A : Matrix m n R) (B : Matrix n l R) := Matrix m l R ⧸ boundaries A B

def Depth (t : R) (A : Matrix m n R) (B : Matrix n l R) (E : Matrix m l R) (d : ℕ) :=
  ∃ W : Ob A B, (boundaries A B).mkQ E = (t^d) • W

theorem depth_iff (t : R) (A : Matrix m n R) (B : Matrix n l R) (E : Matrix m l R) (d : ℕ) :
    Depth t A B E d ↔ ∃ U V W, E = A*U + V*B + t^d • W := by
  have aux (W : Matrix m l R) : (boundaries A B).mkQ E = t^d • (boundaries A B).mkQ W ↔
      E - t^d • W ∈ boundaries A B := by
    rw [← map_smul,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨W,rfl⟩ := (boundaries A B).mkQ_surjective w
    obtain ⟨U,V,e⟩ := (aux W).mp hw
    exact ⟨U,V,W,sub_eq_iff_eq_add.mp e⟩
  · rintro ⟨U,V,W,rfl⟩
    exact ⟨_, (aux W).mpr ⟨U,V,add_sub_cancel_right _ _⟩⟩

def red (N : ℕ) (A : Matrix m l k⟦X⟧) := A.map (cut N)

theorem red_mul (A : Matrix m n k⟦X⟧) (B : Matrix n l k⟦X⟧) :
    red N (A*B) = red N A * red N B := Matrix.map_mul

theorem red_add (A B : Matrix m l k⟦X⟧) :
    red N (A+B) = red N A + red N B := by
  apply Matrix.ext; intro i j; exact map_add (cut N) (A i j) (B i j)

theorem red_sub (A B : Matrix m l k⟦X⟧) :
    red N (A-B) = red N A - red N B := by
  apply Matrix.ext; intro i j; exact map_sub (cut N) (A i j) (B i j)

theorem red_smul (a : k⟦X⟧) (A : Matrix m l k⟦X⟧) :
    red N (a • A) = (cut N a) • red N A := by
  apply Matrix.ext; intro i j; exact map_mul (cut N) a (A i j)

theorem red_surj (A : Matrix m l (ModT k N)) :
    ∃ B : Matrix m l k⟦X⟧, red N B = A := by
  choose b hb using fun i j => Ideal.Quotient.mk_surjective (A i j)
  exact ⟨Matrix.of b, Matrix.ext (fun i j => hb i j)⟩

theorem high_iff (A : Matrix m l k⟦X⟧) : High N A ↔ red N A = 0 := by
  constructor
  · intro h; exact Matrix.ext fun i j => (null_iff _).mpr (h i j)
  · intro h i j; exact (null_iff _).mp (congrArg (fun M => M i j) h)

theorem factor (A : Matrix m l k⟦X⟧) : High N A ↔ ∃ E, A = (X:k⟦X⟧)^N • E := by
  constructor
  · intro h
    choose b hb using h
    exact ⟨Matrix.of b,Matrix.ext fun i j => hb i j⟩
  · rintro ⟨E,rfl⟩ i j; exact ⟨E i j,rfl⟩

theorem cancel {A B : Matrix m l k⟦X⟧} (h : (X:k⟦X⟧)^N • A = (X:k⟦X⟧)^N • B) :
    A = B := by
  apply Matrix.ext; intro i j
  exact mul_left_cancel₀ (pow_ne_zero N X_ne_zero) (congrArg (fun M => M i j) h)

theorem near_iff (A B : Matrix m l k⟦X⟧) : Near N A B ↔ red N A = red N B := by
  change High N (A-B) ↔ _
  rw [high_iff,red_sub,sub_eq_zero]

theorem naturality {m' n' l' : Type} [Fintype n'] [Fintype m] [Fintype l']
    {A : Matrix m n k⟦X⟧} {B : Matrix n l k⟦X⟧} {E : Matrix m l k⟦X⟧}
    {A' : Matrix m' n' k⟦X⟧} {B' : Matrix n' l' k⟦X⟧} {E' : Matrix m' l' k⟦X⟧}
    (e : A*B = (X:k⟦X⟧)^N • E) (e' : A'*B' = (X:k⟦X⟧)^N • E')
    (F : Matrix m' m (ModT k N)) (G : Matrix n' n (ModT k N)) (H : Matrix l' l (ModT k N))
    (a : F * red N A = red N A' * G) (b : G * red N B = red N B' * H) :
    (boundaries (red N A') (red N B)).mkQ (F * red N E) =
      (boundaries (red N A') (red N B)).mkQ (red N E' * H) := by
  obtain ⟨f,rfl⟩ := red_surj F
  obtain ⟨g,rfl⟩ := red_surj G
  obtain ⟨h,rfl⟩ := red_surj H
  rw [←red_mul,←red_mul] at a b
  obtain ⟨U,u⟩ := (factor _).mp ((high_iff _).mpr (show red N (g*B-B'*h) = 0 by
    rw [red_sub,b,sub_self]))
  obtain ⟨V,v⟩ := (factor _).mp ((high_iff _).mpr (show red N (f*A-A'*g) = 0 by
    rw [red_sub,a,sub_self]))
  have diff : f*E-E'*h = A'*U+V*B := by
    apply cancel (N:=N)
    rw [smul_sub,← Matrix.mul_smul,← Matrix.smul_mul,← e,← e',smul_add,
        ← Matrix.mul_smul,← Matrix.smul_mul,← u,← v,Matrix.mul_sub,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]; abel
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨red N U,red N V,?_⟩
  simpa only [red_sub,red_add,red_mul] using congrArg (red N) diff

end
end TwoStep
