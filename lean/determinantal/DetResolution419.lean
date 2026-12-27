import DetExact419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

variable (A : Matrix ι ι R)
local notation "D" => hypersurface A.det
local notation "P" => Space ι D
abbrev presented := cokernel (diff A 0)
abbrev aug := cokernel.π (diff A 0)
variable [IsDomain R]
def complex (h : A.det ≠ 0) : ChainComplex (ModuleCat D) ℕ :=
  ChainComplex.of (fun _ => P) (diff A) (square A h)
theorem period_exact (h : A.det ≠ 0) (n : ℕ) :
    (ShortComplex.mk _ _ (square A h n)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  exact fun v => (exact_diff A h n v).mp
theorem complex_positive_exact (hf : A.det ≠ 0) (n : ℕ) :
    (complex A hf).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by apply ComplexShape.prev_eq'; rfl) (by simp)]
  have h1 : (complex A hf).d (n+2) (n+1) = diff A (n+1) :=
    ChainComplex.of_d (fun _ => P) (diff A) (square A hf) (n+1)
  have h2 : (complex A hf).d (n+1) n = diff A n :=
    ChainComplex.of_d (fun _ => P) (diff A) (square A hf) n
  change (ShortComplex.mk ((complex A hf).d (n+2) (n+1))
    ((complex A hf).d (n+1) n) _).Exact
  simp only [h1,h2]
  exact period_exact A hf n



def augmentation (hf : A.det≠0) :
    complex A hf ⟶ (ChainComplex.single₀ (ModuleCat D)).obj (presented A) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨aug A,by
      have e : (complex A hf).d 1 0=diff A 0 := ChainComplex.of_d (fun _ => Space ι (hypersurface A.det)) (diff A) (square A hf) 0
      rw [e];exact cokernel.condition _⟩

theorem each_projective (hf : A.det≠0) (n : ℕ) :
    Projective ((complex A hf).X n) := by
  change Projective P
  exact ModuleCat.projective_of_free (Pi.basisFun D ι)

theorem aug_quasi (hf : A.det ≠ 0)  :
    QuasiIso (augmentation A hf) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | succ n =>
    exact (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).mpr
      (complex_positive_exact A hf n)
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff]
    let K := complex A hf
    let T := (ChainComplex.single₀ (ModuleCat D)).obj (presented A)
    let V := HomologicalComplex.shortComplexFunctor' (ModuleCat D) (ComplexShape.down ℕ) 1 0 0
    let S := V.obj K
    let S' := V.obj T
    let φ : S ⟶ S' := V.map (augmentation A hf)
    change ShortComplex.QuasiIso φ
    have hSg : S.g = 0 := by
      change K.d 0 0 = 0
      apply HomologicalComplex.shape
      decide
    have hSf : S.f = diff A 0 := by
      change K.d 1 0 = diff A 0
      have e := ChainComplex.of_d (fun _ => P) (diff A) (square A hf) 0
      exact e.trans rfl
    have hS'f : S'.f = 0 := by
      change T.d 1 0 = 0
      apply HomologicalComplex.single_obj_d
    have hS'g : S'.g = 0 := by
      change T.d 0 0 = 0
      apply HomologicalComplex.single_obj_d
    have hψ : S.f ≫ aug A = 0 := by rw [hSf];exact cokernel.condition _
    let c : CokernelCofork S.f := CokernelCofork.ofπ (aug A) hψ
    have hc' (f : P ⟶ P) (e : f = diff A 0) (h : f ≫ aug A = 0) :
        IsColimit (CokernelCofork.ofπ (aug A) h) := by
      subst f
      exact cokernelIsCokernel (diff A 0)
    have hc : IsColimit c := hc' S.f hSf hψ
    let h₁ := ShortComplex.RightHomologyData.ofIsColimitCokernelCofork S hSg c hc
    let h₂ := ShortComplex.RightHomologyData.ofZeros S' hS'f hS'g
    rw [ShortComplex.quasiIso_iff_isIso_rightHomologyMap' φ h₁ h₂]
    have hf0 : φ.τ₂ = aug A := by
      change (augmentation A hf).f 0 = _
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

noncomputable def resolution (hf : A.det ≠ 0)  :
    ProjectiveResolution (presented A) where
  complex := complex A hf
  projective := each_projective A hf
  «π» := augmentation A hf
  quasiIso := aug_quasi A hf


end Det419
