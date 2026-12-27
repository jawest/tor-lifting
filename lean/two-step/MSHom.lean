import MSAssembly
open PowerSeries Matrix SmithJet TwoStep
namespace ManyStep
noncomputable section
variable {F : ℕ → Type} [∀ i, Fintype (F i)] {R : Type} [CommRing R]

def cocycles (a : Seq F R) : Submodule R (Pairs F R) where
  carrier := {E | ∀ i, a i * E (i+1) = E i * a (i+2)}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro E G e g i
    simp only [Pi.add_apply,Matrix.mul_add,Matrix.add_mul,e i,g i]
  smul_mem' := by
    intro r E e i
    simp only [Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,e i]

def cob (a : Seq F R) : Seq F R →ₗ[R] Pairs F R where
  toFun U i := a i * U (i+1) + U i * a (i+1)
  map_add' := by
    intro U V; funext i
    simp only [Pi.add_apply,Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' := by
    intro r U; funext i
    simp only [RingHom.id_apply,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,smul_add]

theorem bd_cycle {a : Seq F R} (h : ∀ i, a i * a (i+1) = 0) :
    LinearMap.range (cob a) ≤ cocycles a := by
  rintro _ ⟨U,rfl⟩ i
  change a i * (a (i+1) * U (i+2) + U (i+1) * a (i+2)) =
    (a i * U (i+1) + U i * a (i+1)) * a (i+2)
  rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,h,Matrix.zero_mul,zero_add,
    Matrix.mul_assoc (U i),h,Matrix.mul_zero,add_zero,Matrix.mul_assoc]

abbrev coker (a : Seq F R) := Pairs F R ⧸ LinearMap.range (cob a)
def project (a : Seq F R) : Pairs F R →ₗ[R] coker a := (LinearMap.range (cob a)).mkQ

/-- For a complex, H² End represented by the image of cycles in the cokernel. -/
def cohom (a : Seq F R) : Submodule R (coker a) := (cocycles a).map (project a)

def InDepth (t : R) (a : Seq F R) (E : Pairs F R) (d : ℕ) :=
  ∃ W : cohom a, project a E = t^d • (W : coker a)

def AmbientDepth (t : R) (a : Seq F R) (E : Pairs F R) (d : ℕ) :=
  ∃ W : coker a, project a E = t^d • W

theorem depth_test (t : R) (a : Seq F R) (E : Pairs F R) (d : ℕ) :
    InDepth t a E d ↔ ∃ U W, W ∈ cocycles a ∧ E = cob a U + t^d • W := by
  have test (W : Pairs F R) : project a E = t^d • project a W ↔
      E - t^d • W ∈ LinearMap.range (cob a) := by
    rw [← map_smul,← sub_eq_zero,← map_sub,← LinearMap.mem_ker]
    unfold project
    rw [Submodule.ker_mkQ]
  constructor
  · rintro ⟨⟨w,hw⟩,e⟩
    obtain ⟨W,hW,rfl⟩ := hw
    obtain ⟨U,u⟩ := (test W).mp e
    exact ⟨U,W,hW,sub_eq_iff_eq_add.mp u.symm⟩
  · rintro ⟨U,W,c,w⟩
    exact ⟨⟨project a W,⟨W,c,rfl⟩⟩,(test W).mpr ⟨U,(sub_eq_iff_eq_add.mpr w).symm⟩⟩

theorem pairs_of_ambient {t : R} {a : Seq F R} {E : Pairs F R} {d : ℕ}
    (h : AmbientDepth t a E d) (i : ℕ) : Depth t (a i) (a (i+1)) (E i) d := by
  obtain ⟨w,h⟩ := h
  obtain ⟨W,rfl⟩ := (LinearMap.range (cob a)).mkQ_surjective w
  change project a E = t^d • project a W at h
  rw [← map_smul,← sub_eq_zero,← map_sub,← LinearMap.mem_ker] at h
  unfold project at h
  rw [Submodule.ker_mkQ] at h
  obtain ⟨U,hu⟩ := h
  apply (depth_iff _ _ _ _ _).mpr
  exact ⟨U (i+1),U i,W i,congrFun (sub_eq_iff_eq_add.mp hu.symm) i⟩
end
end ManyStep
