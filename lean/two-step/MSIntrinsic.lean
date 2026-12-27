import MSDepth
open PowerSeries Matrix SmithJet TwoStep
namespace ManyStep
noncomputable section
variable {k : Type} [Field k] {F : ℕ → Type} [∀ i, Fintype (F i)] {N : ℕ}
variable {a : Seq F (ModT k N)}

def Represents (a : Seq F (ModT k N)) (c : coker a) :=
  ∃ (A : Seq F k⟦X⟧) (E : Pairs F k⟦X⟧),
    residue N A = a ∧ factors N A E ∧ project a (reduce N E) = c

omit [∀ i, Fintype (F i)] in
theorem scale0 {R : Type} [CommRing R] (t : R) (E : Pairs F R) :
    t^0 • E = E := by rw [pow_zero,one_smul]

theorem unique_class (jet : ∀ i, a i * a (i+1) = 0) : ∃! c, Represents a c := by
  choose A h using fun i => red_surj (a i)
  have hA : residue N A = a := funext h
  subst a
  have good (i : ℕ) : High N (A i * A (i+1)) := by
    rw [high_iff,red_mul]; exact jet i
  obtain ⟨E,e⟩ := residual_exists good
  refine ⟨_,⟨A,E,rfl,e,rfl⟩,?_⟩
  rintro _ ⟨B,W,hB,w,rfl⟩
  have near : ∀ i, Near N (B i) (A i) := fun i => (near_iff _ _).mpr (congrFun hB i)
  obtain ⟨V,u⟩ := transition (d:=0) e near w
  rw [scale0] at u
  symm
  rw [u,map_add]
  have z : project (residue N A) (cob (residue N A) V) = 0 := by
    rw [← LinearMap.mem_ker]
    unfold project
    rw [Submodule.ker_mkQ]
    exact ⟨V,rfl⟩
  rw [z,zero_add]

def theta (jet : ∀ i, a i * a (i+1) = 0) : coker a :=
  (unique_class jet).exists.choose

theorem theta_mem (jet : ∀ i, a i * a (i+1) = 0) :
    theta jet ∈ cohom a := by
  have spec : Represents a (theta jet) := (unique_class jet).exists.choose_spec
  obtain ⟨A,E,rfl,e,key⟩ := spec
  exact ⟨_,residual_cycle e N,key⟩

theorem intrinsic (jet : ∀ i, a i * a (i+1) = 0) (d : ℕ) :
    ((∃ D : Seq F k⟦X⟧, residue N D = a ∧ ∀ i, D i * D (i+1) = 0) ↔ theta jet = 0) ∧
    ((∃ D : Seq F k⟦X⟧, residue N D = a ∧ ∀ i, High (N+d) (D i * D (i+1))) ↔
      ∃ W : cohom a, theta jet = (cut N (X:k⟦X⟧))^d • (W : coker a)) ∧
    ((∃ D : Seq F k⟦X⟧, residue N D = a ∧ ∀ i, High (N+d) (D i * D (i+1))) ↔
      ∃ W : coker a, theta jet = (cut N (X:k⟦X⟧))^d • W) := by
  have spec : Represents a (theta jet) := (unique_class jet).exists.choose_spec
  obtain ⟨A,E,rfl,e,key⟩ := spec
  have iff_near (D : Seq F k⟦X⟧) : residue N D = residue N A ↔ ∀ i, Near N (D i) (A i) :=
    ⟨fun h i => (near_iff _ _).mpr (congrFun h i),
      fun h => funext fun i => (near_iff _ _).mp (h i)⟩
  rw [←key]
  simp only [iff_near]
  exact ⟨formal_detector e,complex_detector e d⟩
end
end ManyStep
