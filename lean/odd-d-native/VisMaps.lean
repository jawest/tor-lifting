import ShiftMatrices
namespace DFour.Odd.Vis
noncomputable section
open Shift
variable {R : Type*} [CommRing R]
def md (x y z u : R) : Four R →ₗ[R] Four R where
  toFun v := x • v-dm y z u v
  map_add' v w := by ext <;> simp [dm] <;> ring
  map_smul' c v := by ext <;> simp [dm] <;> ring
def me (x y z u : R) : Four R →ₗ[R] Four R where
  toFun v := x • v+dm y z u v
  map_add' v w := by ext <;> simp [dm] <;> ring
  map_smul' c v := by ext <;> simp [dm] <;> ring

def arrow (y u : R) : V R →ₗ[R] Four R where
  toFun := rawF y u
  map_add' v w := by ext <;> simp [rawF,mul_add,add_comm]
  map_smul' c v := by ext <;> simp [rawF] <;> ring

theorem mf (x y z u : R) (v : Four R) :
    md x y z u (me x y z u v)=(x^2-z*(y^2-z*u^2)) • v ∧
    me x y z u (md x y z u v)=(x^2-z*(y^2-z*u^2)) • v := by
  constructor <;> ext <;> simp [md,me,dm] <;> ring

theorem chain_f (x y z u : R) (v : V R) :
    arrow y u (d x z (y^2-z*u^2) v)=md x y z u (arrow y u v) ∧
    arrow y u (e x z (y^2-z*u^2) v)=me x y z u (arrow y u v) := by
  constructor <;> ext <;> simp [d,e,mat,md,me,dm,arrow,rawF] <;> ring

abbrev mcy (x y z u : R) := LinearMap.ker (md x y z u)
abbrev mbd (x y z u : R) := (LinearMap.range (me x y z u)).comap (mcy x y z u).subtype
abbrev mh (x y z u : R) := mcy x y z u ⧸ mbd x y z u

def fcy (x y z u : R) : Cy x z (y^2-z*u^2) →ₗ[R] mcy x y z u :=
  ((arrow y u).comp (Cy x z (y^2-z*u^2)).subtype).codRestrict _ (by
    intro v
    change md x y z u (arrow y u v.val)=0
    rw [←(chain_f x y z u _).1,show d x z (y^2-z*u^2) v.val=0 from v.property,map_zero])

def fh (x y z u : R) : H x z (y^2-z*u^2) →ₗ[R] mh x y z u :=
  Submodule.mapQ _ _ (fcy x y z u) (by
    intro v hv
    change ∃ w, e x z (y^2-z*u^2) w=v.val at hv
    obtain ⟨w,hw⟩ := hv
    change ∃ w, me x y z u w=arrow y u v.val
    exact ⟨arrow y u w,by rw [←hw,(chain_f x y z u _).2]⟩)

def Silent (x y z u t : R) := ∀ v, t • fh x y z u v=0
theorem silent (x y z u t : R) :
    Silent x y z u t ↔ ∀ v, d x z (y^2-z*u^2) v=0 → ∃ w, me x y z u w=t • rawF y u v := by
  constructor
  · intro ht v hv
    have hz := ht ((Bd x z (y^2-z*u^2)).mkQ ⟨v,hv⟩)
    change t • (mbd x y z u).mkQ (fcy x y z u ⟨v,hv⟩)=0 at hz
    rw [←map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  intro ht v
  obtain ⟨w,rfl⟩ := (Bd x z (y^2-z*u^2)).mkQ_surjective v
  change t • (mbd x y z u).mkQ (fcy x y z u w)=0
  rw [←map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ht w.val w.property

end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.mf
#print axioms DFour.Odd.Vis.chain_f
#print axioms DFour.Odd.Vis.silent
