import EvenAction419
import EvenCompare419

namespace EvenMatrix419
open OddCentral419 EvenMiddle419 EvenCycles419 AToricScalar419 CategoryTheory
open AToricHomologyTest419 EvenBase419
open Matrix hiding diag
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

noncomputable def entry (A : M S) : F S ⟶ F S :=
  matrix (A 0 0) (A 0 1) (A 1 0) (A 1 1)

def vec (v : F S) : Fin 2 → S := ![v.1,v.2]

theorem vec_inj : Function.Injective (vec (S:=S)) := by
  intro x y h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

theorem vec_surj : Function.Surjective (vec (S:=S)) := by
  intro v
  exact ⟨(v 0,v 1),by funext i;fin_cases i <;> rfl⟩

theorem vec_zero : vec (0 : F S) = 0 := by funext i;fin_cases i <;> rfl
theorem vec_smul (s : S) (v : F S) : vec (s • v) = s • vec v := by
  funext i;fin_cases i <;> rfl

theorem vec_mul (A : M S) (v : F S) : vec (entry A v) = A *ᵥ vec v := by
  change vec (S:=S) (A 0 0*v.1+A 0 1*v.2,A 1 0*v.1+A 1 1*v.2) = _
  funext i;fin_cases i <;> simp [vec,mulVec,dotProduct,Fin.sum_univ_two]

theorem cycle_iff (A C : M S) (s : S) :
    (∀ u : F S, entry A u=0 → ∃ w : F S, entry C w=s • u) ↔ Kills A C s := by
  constructor
  · intro h v hv
    obtain ⟨u,rfl⟩ := vec_surj v
    obtain ⟨w,hw⟩ := h u (vec_inj (by rw [vec_mul,vec_zero,hv]))
    exact ⟨vec w,by rw [←vec_mul,hw,vec_smul]⟩
  intro h u hu
  obtain ⟨w,hw⟩ := h (vec u) (by rw [←vec_mul,hu,vec_zero])
  obtain ⟨q,rfl⟩ := vec_surj w
  exact ⟨q,vec_inj (by rw [vec_mul,hw,vec_smul])⟩

theorem measured (f : R →+* S) {X : ModuleCat.{u} R} (P : ProjectiveResolution X)
    (A C : M S) (s : S)
    (E₁ : (baseShort f P).X₁ ≅ F S) (E₂ : (baseShort f P).X₂ ≅ F S)
    (E₃ : (baseShort f P).X₃ ≅ F S)
    (hg : (baseShort f P).g ≫ E₃.hom = E₂.hom ≫ entry A)
    (hf : (baseShort f P).f ≫ E₂.hom = E₁.hom ≫ entry C) :
    torAction f s X = 0 ↔ Kills A C s := by
  let I := endpointIso f P
  refine (action_zero f P s).trans ((kills_congr I I s (𝟙 _) (𝟙 _) (by simp)).trans ?_)
  have h := kills_coordinates (𝟙 (baseShort f P)) s E₂ E₃ E₁ E₂
    (entry A) (entry C) (𝟙 (F S)) hg hf (by change 𝟙 _ ≫ _ = _ ≫ 𝟙 _; simp)
  rw [show ShortComplex.homologyMap (𝟙 (baseShort f P)) = 𝟙 _ from
    (ShortComplex.homologyFunctor _).map_id _] at h
  exact h.trans (cycle_iff A C s)

#print axioms measured
end EvenMatrix419
