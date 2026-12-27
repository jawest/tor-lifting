import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono

namespace SmithJet.Homology
open CategoryTheory CategoryTheory.Limits
universe v
variable {R : Type v} [CommRing R]
variable (S T : ShortComplex (ModuleCat.{v} R))

noncomputable def cl : ModuleCat.of R (LinearMap.ker S.g.hom) ⟶ S.homology :=
  S.moduleCatCyclesIso.inv ≫ S.homologyπ

theorem cl_surj : Function.Surjective (cl S) := by
  apply (ModuleCat.epi_iff_surjective _).mp
  unfold cl
  infer_instance

theorem cl_zero_iff (u : LinearMap.ker S.g.hom) :
    cl S u = 0 ↔ ∃ v : S.X₁, S.f v = u.val := by
  have h : cl S ≫ S.moduleCatHomologyIso.hom = S.moduleCatHomologyπ := by
    rw [cl,S.moduleCatCyclesIso_inv_π]
    simp
  have hh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) u
  change S.moduleCatHomologyIso.hom (cl S u) = S.moduleCatHomologyπ u at hh
  constructor
  · intro e
    have hz : S.moduleCatHomologyπ u = 0 := by rw [← hh,e]; exact map_zero _
    change Submodule.Quotient.mk u = 0 at hz
    obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    exact ⟨v,congrArg Subtype.val hv⟩
  · rintro ⟨v,hv⟩
    have hz : S.moduleCatHomologyπ u = 0 := by
      change Submodule.Quotient.mk u = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,Subtype.ext hv⟩
    have inj : Function.Injective S.moduleCatHomologyIso.hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply inj
    rw [hh,hz,map_zero]


end SmithJet.Homology
namespace SmithJet
open CategoryTheory CategoryTheory.Limits
noncomputable section
variable {R B : Type} [CommRing R] [CommRing B]

structure Segment (R : Type) [CommRing R] where
  P₀ : ModuleCat.{0} R
  P₁ : ModuleCat.{0} R
  P₂ : ModuleCat.{0} R
  X : P₁ ⟶ P₀
  Y : P₂ ⟶ P₁
  p₀ : Projective P₀
  p₁ : Projective P₁
  p₂ : Projective P₂
  exact₁ : ∀ v, X v=0 ↔ ∃ w, Y w=v

namespace Segment
variable (s : Segment R)
abbrev M := ModuleCat.of R (s.P₀ ⧸ LinearMap.range s.X.hom)
def aug : s.P₀ ⟶ s.M := ModuleCat.ofHom (LinearMap.range s.X.hom).mkQ

theorem square : s.Y ≫ s.X=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun v => (s.exact₁ _).mpr ⟨v,rfl⟩

def chain := ChainComplex.mk s.P₀ s.P₁ s.P₂ s.X s.Y s.square
    (fun S => ⟨_, Projective.d S.f, by simp⟩)

theorem positive (i : ℕ) : s.chain.ExactAt (i+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (i+1+1) (i+1) i (by simp) (by simp)]
  dsimp [chain,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.mk]
  simp only [ChainComplex.of_d]
  cases i with
  | zero =>
    exact (ShortComplex.moduleCat_exact_iff (ShortComplex.mk _ _ s.square)).mpr
      (fun v => (s.exact₁ v).mp)
  | succ i =>
    cases i <;> apply exact_d_f

theorem proj (i : ℕ) : Projective (s.chain.X i) := by
  obtain (_ | _ | _ | _ | i) := i
  · exact s.p₀
  · exact s.p₁
  · exact s.p₂
  · apply Projective.projective_over
  apply Projective.projective_over

theorem az : s.X ≫ s.aug=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range s.X.hom)).mpr ⟨v,rfl⟩

def augmentation : s.chain ⟶ (ChainComplex.single₀ (ModuleCat R)).obj s.M :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨s.aug,by simpa [chain] using s.az⟩

theorem quasi : QuasiIso s.augmentation := by
  rw [quasiIso_iff]
  intro i
  cases i with
  | succ i =>
    exact (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).mpr
      (s.positive i)
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
    · dsimp
      refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
        (show (ShortComplex.mk s.X s.aug s.az).Exact ∧ Epi s.aug from
          ⟨(ShortComplex.moduleCat_exact_iff _).mpr fun _ => (Submodule.Quotient.mk_eq_zero _).mp,
           (ModuleCat.epi_iff_surjective _).mpr (LinearMap.range s.X.hom).mkQ_surjective⟩)
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [chain]) (by simp [augmentation])
    all_goals rfl

def res : ProjectiveResolution s.M where
  complex := s.chain
  projective := s.proj
  «π» := s.augmentation
  quasiIso := s.quasi

variable (ρ : R →+* B)
abbrev extF := ModuleCat.extendScalars.{0,0,0} ρ
instance extendAdditive : (ModuleCat.extendScalars.{0,0,0} ρ).Additive := by
  letI : (ModuleCat.extendScalars.{0,0,0} ρ).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj ρ).isLeftAdjoint
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (ModuleCat.extendScalars.{0,0,0} ρ)
  exact Functor.additive_of_preservesBinaryBiproducts _
abbrev tor := ((extF ρ).leftDerived 1).obj s.M
def row : ShortComplex (ModuleCat B) :=
  ShortComplex.mk ((extF ρ).map s.Y) ((extF ρ).map s.X)
    (by rw [←Functor.map_comp,s.square,Functor.map_zero])

def compare : s.tor ρ ≅ (s.row ρ).homology := by
  let H := ShortComplex.homologyFunctor (ModuleCat B)
  let via := HomologicalComplex.homologyFunctorIso' (ModuleCat B) (ComplexShape.down ℕ)
    2 1 0 (by apply ComplexShape.prev_eq';rfl) (by simp)
  refine s.res.isoLeftDerivedObj (extF ρ) 1 ≪≫ via.app _ ≪≫ H.mapIso ?_
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ (extF ρ).map s.Y=(extF ρ).map (s.chain.d 2 1) ≫ 𝟙 _
    simp [chain]
  change 𝟙 _ ≫ (extF ρ).map s.X=(extF ρ).map (s.chain.d 1 0) ≫ 𝟙 _
  simp [chain]
end Segment
end
end SmithJet
