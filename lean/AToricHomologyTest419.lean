import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono

namespace AToricHomologyTest419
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

variable {S T}

theorem image_cyc (φ : S ⟶ T) (u : LinearMap.ker S.g.hom) :
    T.g (φ.τ₂ u.val) = 0 := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom φ.comm₂₃) u.val
  change T.g (φ.τ₂ u.val) = φ.τ₃ (S.g u.val) at h
  rw [h,show S.g u.val = 0 from u.property,map_zero]

theorem cl_map (φ : S ⟶ T) (u : LinearMap.ker S.g.hom) :
    ShortComplex.homologyMap φ (cl S u) =
      cl T ⟨φ.τ₂ u.val,image_cyc φ u⟩ := by
  let q : LinearMap.ker T.g.hom := ⟨φ.τ₂ u.val,image_cyc φ u⟩
  have E : T.moduleCatCyclesIso.inv q =
      ShortComplex.cyclesMap φ (S.moduleCatCyclesIso.inv u) := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i φ))
      (S.moduleCatCyclesIso.inv u)
    change T.iCycles (ShortComplex.cyclesMap φ (S.moduleCatCyclesIso.inv u)) =
      φ.τ₂ (S.iCycles (S.moduleCatCyclesIso.inv u)) at h
    have hS := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_iCycles) u
    have hT := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom T.moduleCatCyclesIso_inv_iCycles) q
    change S.iCycles (S.moduleCatCyclesIso.inv u) = u.val at hS
    change T.iCycles (T.moduleCatCyclesIso.inv q) = q.val at hT
    rw [h,hS,hT]
  have hh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.homologyπ_naturality φ))
    (S.moduleCatCyclesIso.inv u)
  change ShortComplex.homologyMap φ (S.homologyπ (S.moduleCatCyclesIso.inv u)) =
    T.homologyπ (ShortComplex.cyclesMap φ (S.moduleCatCyclesIso.inv u)) at hh
  change _ = T.homologyπ (T.moduleCatCyclesIso.inv q)
  rw [E]
  exact hh

theorem annihilates_image_iff (φ : S ⟶ T) (r : R) :
    (∀ h : S.homology, r • ShortComplex.homologyMap φ h = 0) ↔
    ∀ u : S.X₂, S.g u = 0 → ∃ v : T.X₁, T.f v = r • φ.τ₂ u := by
  constructor
  · intro h u hu
    let w : LinearMap.ker S.g.hom := ⟨u,hu⟩
    have e := h (cl S w)
    rw [cl_map φ w,← map_smul] at e
    exact (cl_zero_iff T _).mp e
  · intro h x
    obtain ⟨w,rfl⟩ := cl_surj S x
    rw [cl_map φ w,← map_smul]
    exact (cl_zero_iff T _).mpr (h w.val w.property)

def kills {M N : ModuleCat.{v} R} (r : R) (f : M ⟶ N) : Prop :=
  ∀ q : M, r • f q = 0

theorem kills_congr {A B C D : ModuleCat.{v} R}
    (i : A ≅ C) (j : B ≅ D) (r : R) (f : A ⟶ B) (g : C ⟶ D)
    (comm : f ≫ j.hom = i.hom ≫ g) :
    kills r f ↔ kills r g := by
  have step (p : A) : j.hom (r • f p) = r • g (i.hom p) := by
    rw [map_smul]
    exact congrArg (r • ·)
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom comm) p)
  constructor
  · intro hf q
    have h := step (i.inv q)
    rw [hf,map_zero] at h
    have hi : i.hom (i.inv q) = q :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom i.inv_hom_id) q
    rw [hi] at h
    exact h.symm
  · intro hg p
    have h := step p
    rw [hg] at h
    exact (ModuleCat.mono_iff_injective j.hom).mp inferInstance (h.trans (map_zero _).symm)

theorem kills_coordinates {X₂ X₃ Y₁ Y₂ : ModuleCat.{v} R} (φ : S ⟶ T) (r : R)
    (i₂ : S.X₂ ≅ X₂) (i₃ : S.X₃ ≅ X₃) (j₁ : T.X₁ ≅ Y₁) (j₂ : T.X₂ ≅ Y₂)
    (d : X₂ ⟶ X₃) (b : Y₁ ⟶ Y₂) (w : X₂ ⟶ Y₂)
    (hd : S.g ≫ i₃.hom = i₂.hom ≫ d)
    (hb : T.f ≫ j₂.hom = j₁.hom ≫ b)
    (hw : φ.τ₂ ≫ j₂.hom = i₂.hom ≫ w) :
    kills r (ShortComplex.homologyMap φ) ↔
      ∀ u : X₂, d u = 0 → ∃ q : Y₁, b q = r • w u := by
  change (∀ q : S.homology, r • ShortComplex.homologyMap φ q = 0) ↔ _
  rw [annihilates_image_iff]
  have d_eq (p : S.X₂) : i₃.hom (S.g p) = d (i₂.hom p) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hd) p
  have b_eq (q : T.X₁) : j₂.hom (T.f q) = b (j₁.hom q) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hb) q
  have w_eq (p : S.X₂) : j₂.hom (r • φ.τ₂ p) = r • w (i₂.hom p) := by
    rw [map_smul]
    exact congrArg (r • ·) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hw) p)
  have hi (p : X₂) : i₂.hom (i₂.inv p) = p :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom i₂.inv_hom_id) p
  have hj (q : Y₁) : j₁.hom (j₁.inv q) = q :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom j₁.inv_hom_id) q
  constructor
  · intro h p hp
    have d0 : S.g (i₂.inv p) = 0 := by
      apply (ModuleCat.mono_iff_injective i₃.hom).mp inferInstance
      rw [d_eq,hi,hp,map_zero]
    obtain ⟨q,hq⟩ := h _ d0
    refine ⟨j₁.hom q,?_⟩
    rw [← b_eq,hq,w_eq,hi]
  · intro h p hp
    have d0 : d (i₂.hom p) = 0 := by rw [← d_eq,hp,map_zero]
    obtain ⟨q,hq⟩ := h _ d0
    refine ⟨j₁.inv q,?_⟩
    apply (ModuleCat.mono_iff_injective j₂.hom).mp inferInstance
    rw [b_eq,hj,w_eq,hq]

#print axioms kills_congr
#print axioms kills_coordinates

#print axioms cl_zero_iff
#print axioms cl_map
#print axioms annihilates_image_iff
end AToricHomologyTest419
