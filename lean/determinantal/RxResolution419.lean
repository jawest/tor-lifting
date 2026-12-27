import DetNative419
noncomputable section
namespace Rect419
open CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {R B : Type} [CommRing R] [CommRing B]

variable (S : ShortComplex (ModuleCat R))

def complex := ChainComplex.mk S.X₃ S.X₂ S.X₁ S.g S.f S.zero
    (fun T => ⟨_, Projective.d T.f, by simp⟩)

theorem pos (h : S.Exact) (n : ℕ) : (complex S).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp)]
  dsimp [complex, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', ChainComplex.mk]
  simp only [ChainComplex.of_d]
  match n with
  | 0 => exact h
  | n + 1 => apply exact_d_f

abbrev presented := cokernel S.g
abbrev aug := cokernel.π S.g

def augmentation : complex S ⟶ (ChainComplex.single₀ (ModuleCat R)).obj (presented S) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨aug S,by
    rw [show (complex S).d 1 0=S.g by simp [complex]]
    exact cokernel.condition _⟩

theorem projective [Projective S.X₁] [Projective S.X₂] [Projective S.X₃] (n : ℕ) :
    Projective ((complex S).X n) := by
  obtain (_ | _ | _ | n) := n
  · exact (inferInstance : Projective S.X₃)
  · exact (inferInstance : Projective S.X₂)
  · exact (inferInstance : Projective S.X₁)
  · apply Projective.projective_over

theorem aug_quasi (hf : S.Exact) :
    QuasiIso (augmentation S) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | succ n =>
    exact (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).mpr
      (pos S hf n)
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff]
    let K := complex S
    let T := (ChainComplex.single₀ (ModuleCat R)).obj (presented S)
    let V := HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.down ℕ) 1 0 0
    let Z := V.obj K
    let Z' := V.obj T
    let φ : Z ⟶ Z' := V.map (augmentation S)
    change ShortComplex.QuasiIso φ
    have hSg : Z.g = 0 := by
      change K.d 0 0 = 0
      apply HomologicalComplex.shape
      decide
    have hSf : Z.f = S.g := by
      change K.d 1 0 = S.g
      simp [K,complex]
    have hS'f : Z'.f = 0 := by
      change T.d 1 0 = 0
      apply HomologicalComplex.single_obj_d
    have hS'g : Z'.g = 0 := by
      change T.d 0 0 = 0
      apply HomologicalComplex.single_obj_d
    have hψ : Z.f ≫ aug S = 0 := by rw [hSf];exact cokernel.condition _
    let c : CokernelCofork Z.f := CokernelCofork.ofπ (aug S) hψ
    have hc' (f : S.X₂ ⟶ S.X₃) (e : f = S.g) (h : f ≫ aug S = 0) :
        IsColimit (CokernelCofork.ofπ (aug S) h) := by
      subst f
      exact cokernelIsCokernel (S.g)
    have hc : IsColimit c := hc' Z.f hSf hψ
    let h₁ := ShortComplex.RightHomologyData.ofIsColimitCokernelCofork Z hSg c hc
    let h₂ := ShortComplex.RightHomologyData.ofZeros Z' hS'f hS'g
    rw [ShortComplex.quasiIso_iff_isIso_rightHomologyMap' φ h₁ h₂]
    have hf0 : φ.τ₂ = aug S := by
      change (augmentation S).f 0 = _
      simp [augmentation]
    let ψ : ShortComplex.RightHomologyMapData φ h₁ h₂ := {
      φQ := 𝟙 _
      φH := 𝟙 _
      commp := by simpa [h₁,h₂,c] using hf0.symm
      commg' := by simp [h₁,h₂]
      commι := by simp [h₁,h₂] }
    rw [ψ.rightHomologyMap'_eq]
    dsimp [ψ]
    infer_instance


def resolution (h : S.Exact) [Projective S.X₁] [Projective S.X₂] [Projective S.X₃] :
    ProjectiveResolution (presented S) where
  complex := complex S
  projective := projective S
  «π» := augmentation S
  quasiIso := aug_quasi S h
end Rect419
