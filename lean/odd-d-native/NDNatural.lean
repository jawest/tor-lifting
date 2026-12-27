import NDObjects
import NDCompare
namespace OddDerived
open DFour DFour.Odd DFour.Odd.Vis CategoryTheory
noncomputable section
set_option maxHeartbeats 800000
variable {R B : Type} [CommRing R] [CommRing B] {x y z u : R}

namespace Good
variable (h : Good x y z u) (ρ : R →+* B)
def two : Chart ρ h.left where
  V := Two B
  D := ModuleCat.ofHom (I (ρ x) (ρ y) (ρ z) (ρ u))
  E := ModuleCat.ofHom (II (ρ x) (ρ y) (ρ z) (ρ u))
  i := AToricScalar419.ciso ρ
  d := mapTwoTwo ρ _ _ (by
    intro v
    have a := (combine_i ρ x z (y^2-z*u^2) v).1
    simp only [map_sub,map_pow,map_mul] at a
    exact a)
  e := mapTwoTwo ρ _ _ (by
    intro v
    have a := (combine_i ρ x z (y^2-z*u^2) v).2
    simp only [map_sub,map_pow,map_mul] at a
    exact a)
def four : Chart ρ h.right where
  V := Quad B
  D := ModuleCat.ofHom (md (ρ x) (ρ y) (ρ z) (ρ u))
  E := ModuleCat.ofHom (me (ρ x) (ρ y) (ρ z) (ρ u))
  i := fourIso ρ
  d := mapQuadQuad ρ _ _ (fun v => (combine_map ρ x y z u v).1)
  e := mapQuadQuad ρ _ _ (fun v => (combine_map ρ x y z u v).2)

def iIso (h : Good x y z u) (ρ : R →+* B) : ModuleCat.of B (H (ρ x) (ρ z) ((ρ y)^2-ρ z*(ρ u)^2)) ≅
    (tor ρ).obj (ModuleCat.of R (I₁ x z)) :=
  (h.two ρ).compare
def mIso (h : Good x y z u) (ρ : R →+* B) : ModuleCat.of B (mh (ρ x) (ρ y) (ρ z) (ρ u)) ≅
    (tor ρ).obj (ModuleCat.of R (M₂ x y z u)) :=
  (h.four ρ).compare

theorem f_natural :
    (h.iIso ρ).hom ≫ (tor ρ).map h.forward.base =
    ModuleCat.ofHom (fh (ρ x) (ρ y) (ρ z) (ρ u)) ≫ (h.mIso ρ).hom := by
  apply Chart.natural (h.two ρ) (h.four ρ) h.forward (ModuleCat.ofHom (arrow (ρ y) (ρ u)))
  · apply mapTwoQuad
    intro v
    change qv ρ (rawF y u v)=rawF (ρ y) (ρ u) (tv ρ v)
    ext <;> simp [tv,qv,rawF]
  intro k
  exact ⟨fcy (ρ x) (ρ y) (ρ z) (ρ u) k,rfl,rfl⟩

theorem g_natural :
    (h.mIso ρ).hom ≫ (tor ρ).map h.back.base =
    ModuleCat.ofHom (gh (ρ x) (ρ y) (ρ z) (ρ u)) ≫ (h.iIso ρ).hom := by
  apply Chart.natural (h.four ρ) (h.two ρ) h.back (ModuleCat.ofHom (backward (ρ y) (ρ u)))
  · apply mapQuadTwo
    intro v
    change tv ρ (rawG y u v)=rawG (ρ y) (ρ u) (qv ρ v)
    ext <;> simp [tv,qv,rawG]
  intro k
  exact ⟨gcy (ρ x) (ρ y) (ρ z) (ρ u) k,rfl,rfl⟩

theorem t_natural :
    (h.mIso ρ).hom ≫ (tor ρ).map h.tau.base =
    ModuleCat.ofHom (th (ρ x) (ρ y) (ρ z) (ρ u)) ≫ (h.mIso ρ).hom := by
  apply Chart.natural (h.four ρ) (h.four ρ) h.tau (ModuleCat.ofHom (twist (ρ z)))
  · apply mapQuadQuad
    intro v
    change qv ρ (rawT z v)=rawT (ρ z) (qv ρ v)
    ext <;> simp [tv,qv,rawT]
  intro k
  exact ⟨tcy (ρ x) (ρ y) (ρ z) (ρ u) k,rfl,rfl⟩

end Good
end
end OddDerived
