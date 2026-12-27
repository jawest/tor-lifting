import AToricPeriodicExact419
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic.Ring

namespace AToricPeriodicBundle419

open CategoryTheory CategoryTheory.Limits AToricPeriodicExact419
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y a b : R)
local notation "F" => rel x y a b
local notation "π" => Ideal.Quotient.mk (Ideal.span {F})
local notation "P" => ModuleCat.of (Q F) (Q F × Q F)

noncomputable def ld : P ⟶ P := ModuleCat.ofHom {
  toFun := lower x y a b
  map_add' := by intros p q; apply Prod.ext <;> simp [lower] <;> ring
  map_smul' := by intros c p; apply Prod.ext <;> simp [lower,smul_eq_mul] <;> ring }
noncomputable def ud : P ⟶ P := ModuleCat.ofHom {
  toFun := upper x y a b
  map_add' := by intros p q; apply Prod.ext <;> simp [upper] <;> ring
  map_smul' := by intros c p; apply Prod.ext <;> simp [upper,smul_eq_mul] <;> ring }

noncomputable def diff (n : ℕ) : P ⟶ P :=
  if n % 2 = 0 then ld x y a b else ud x y a b

theorem diff_square (hf : F ≠ 0) (n : ℕ) :
    diff x y a b (n+1) ≫ diff x y a b n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  by_cases h : n % 2 = 0
  · have h' : (n+1)%2 ≠ 0 := by omega
    simp only [diff,h,h',if_true,if_false]
    exact (lower_exact x y a b hf _).mpr ⟨p,rfl⟩
  · have h' : (n+1)%2 = 0 := by omega
    simp only [diff,h,h',if_true,if_false]
    exact (upper_exact x y a b hf _).mpr ⟨p,rfl⟩

noncomputable def complex (hf : F ≠ 0) : ChainComplex (ModuleCat (Q F)) ℕ :=
  ChainComplex.of (fun _ => P) (diff x y a b) (diff_square x y a b hf)

theorem period_exact (hf : F ≠ 0) (n : ℕ) :
    (ShortComplex.mk _ _ (diff_square x y a b hf n)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro p hp
  by_cases h : n % 2 = 0
  · have h' : (n+1)%2 ≠ 0 := by omega
    simpa [diff,h',ud] using (lower_exact x y a b hf p).mp
      (by simpa [diff,h,ld] using hp)
  · have h' : (n+1)%2 = 0 := by omega
    simpa [diff,h',ld] using (upper_exact x y a b hf p).mp
      (by simpa [diff,h,ud] using hp)

theorem complex_positive_exact (hf : F ≠ 0) (n : ℕ) :
    (complex x y a b hf).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by apply ComplexShape.prev_eq'; rfl) (by simp)]
  have h1 : (complex x y a b hf).d (n+2) (n+1) = diff x y a b (n+1) :=
    ChainComplex.of_d (fun _ => P) (diff x y a b) (diff_square x y a b hf) (n+1)
  have h2 : (complex x y a b hf).d (n+1) n = diff x y a b n :=
    ChainComplex.of_d (fun _ => P) (diff x y a b) (diff_square x y a b hf) n
  change (ShortComplex.mk ((complex x y a b hf).d (n+2) (n+1))
    ((complex x y a b hf).d (n+1) n) _).Exact
  simp only [h1,h2]
  exact period_exact x y a b hf n

abbrev I := Ideal.span ({π x, π a} : Set (Q F))

noncomputable def augHom : P ⟶ ModuleCat.of (Q F) (I x y a b) :=
  ModuleCat.ofHom {
    toFun p := ⟨aug x y a b p, (aug_image x y a b _).mp ⟨p,rfl⟩⟩
    map_add' := by intros p q; apply Subtype.ext; simp [aug]; ring
    map_smul' := by intros c p; apply Subtype.ext; simp [aug,smul_eq_mul]; ring }

omit [IsDomain R] in
theorem aug_surjective : Function.Surjective (augHom x y a b) := by
  intro p
  obtain ⟨q,hq⟩ := (aug_image x y a b p.val).mpr p.property
  exact ⟨q, Subtype.ext hq⟩

theorem aug_square (hx : Prime x) (ha : ¬ x ∣ a) :
    ld x y a b ≫ augHom x y a b = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  exact (aug_exact x y a b hx ha _).mpr ⟨p,rfl⟩

theorem aug_short_exact (hx : Prime x) (ha : ¬ x ∣ a) :
    (ShortComplex.mk _ _ (aug_square x y a b hx ha)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro p hp
  exact (aug_exact x y a b hx ha p).mp (congrArg Subtype.val hp)

noncomputable def augmentation (hf : F ≠ 0) (hx : Prime x) (ha : ¬ x ∣ a) :
    complex x y a b hf ⟶ (ChainComplex.single₀ (ModuleCat (Q F))).obj
      (ModuleCat.of (Q F) (I x y a b)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨augHom x y a b, by
      simpa [complex,diff] using aug_square x y a b hx ha⟩

theorem each_projective (hf : F ≠ 0) (n : ℕ) :
    Projective ((complex x y a b hf).X n) := by
  change Projective P
  exact ModuleCat.projective_of_free
    ((Basis.singleton (PUnit : Type) (Q F)).prod (Basis.singleton (PUnit : Type) (Q F)))

noncomputable def aug_is_cokernel (hx : Prime x) (ha : ¬ x ∣ a) :
    IsColimit (CokernelCofork.ofπ (augHom x y a b) (aug_square x y a b hx ha)) := by
  let S := ShortComplex.mk _ _ (aug_square x y a b hx ha)
  haveI : Epi S.g := (ModuleCat.epi_iff_surjective _).mpr (aug_surjective x y a b)
  exact (aug_short_exact x y a b hx ha).gIsCokernel

theorem aug_quasi (hf : F ≠ 0) (hx : Prime x) (ha : ¬ x ∣ a) :
    QuasiIso (augmentation x y a b hf hx ha) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | succ n =>
    exact (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).mpr
      (complex_positive_exact x y a b hf n)
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff]
    let K := complex x y a b hf
    let T := (ChainComplex.single₀ (ModuleCat (Q F))).obj (ModuleCat.of (Q F) (I x y a b))
    let V := HomologicalComplex.shortComplexFunctor' (ModuleCat (Q F)) (ComplexShape.down ℕ) 1 0 0
    let S := V.obj K
    let S' := V.obj T
    let φ : S ⟶ S' := V.map (augmentation x y a b hf hx ha)
    change ShortComplex.QuasiIso φ
    have hSg : S.g = 0 := by
      change K.d 0 0 = 0
      apply HomologicalComplex.shape
      decide
    have hSf : S.f = ld x y a b := by
      change K.d 1 0 = ld x y a b
      have e := ChainComplex.of_d (fun _ => P) (diff x y a b) (diff_square x y a b hf) 0
      exact e.trans (by simp [diff])
    have hS'f : S'.f = 0 := by
      change T.d 1 0 = 0
      apply HomologicalComplex.single_obj_d
    have hS'g : S'.g = 0 := by
      change T.d 0 0 = 0
      apply HomologicalComplex.single_obj_d
    have hψ : S.f ≫ augHom x y a b = 0 := hSf ▸ aug_square x y a b hx ha
    let c : CokernelCofork S.f := CokernelCofork.ofπ (augHom x y a b) hψ
    have hc' (f : P ⟶ P) (e : f = ld x y a b) (h : f ≫ augHom x y a b = 0) :
        IsColimit (CokernelCofork.ofπ (augHom x y a b) h) := by
      subst f
      exact aug_is_cokernel x y a b hx ha
    have hc : IsColimit c := hc' S.f hSf hψ
    let h₁ := ShortComplex.RightHomologyData.ofIsColimitCokernelCofork S hSg c hc
    let h₂ := ShortComplex.RightHomologyData.ofZeros S' hS'f hS'g
    rw [ShortComplex.quasiIso_iff_isIso_rightHomologyMap' φ h₁ h₂]
    have hf0 : φ.τ₂ = augHom x y a b := by
      change (augmentation x y a b hf hx ha).f 0 = _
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

noncomputable def resolution (hf : F ≠ 0) (hx : Prime x) (ha : ¬ x ∣ a) :
    ProjectiveResolution (ModuleCat.of (Q F) (I x y a b)) where
  complex := complex x y a b hf
  projective := each_projective x y a b hf
  «π» := augmentation x y a b hf hx ha
  quasiIso := aug_quasi x y a b hf hx ha

noncomputable def coneResolution (k : Type*) [Field k] (j l : ℕ) :
    ProjectiveResolution (ModuleCat.of (Cone k j l)
      (I (Xc k) (Yc k) (Zc k^j) (Zc k^l))) :=
  resolution (Xc k) (Yc k) (Zc k^j) (Zc k^l)
    (cone_hyp k j l).1 (cone_hyp k j l).2.1 (cone_hyp k j l).2.2

#print axioms coneResolution

#print axioms aug_quasi
#print axioms resolution

#print axioms each_projective
#print axioms aug_is_cokernel
#print axioms diff_square
#print axioms complex_positive_exact
#print axioms aug_surjective
#print axioms aug_short_exact
#print axioms augmentation

end AToricPeriodicBundle419
