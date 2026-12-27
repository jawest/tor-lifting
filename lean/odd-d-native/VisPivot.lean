import VisLoop
import ShiftRead
namespace DFour.Odd.Vis
noncomputable section
open Shift
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

structure Pivot (D E : M →ₗ[R] M) (F : M → M) (t : R) (d l : ℕ) : Prop where
  cyc : ∀ v, D v=0 ↔ ∃ w, F w=v
  bd : ∀ v, (∃ w, E w=F v) ↔ ∃ w, v=t^(d+l) • w
  test : ∀ v w, (∃ u, E u=F (t^d • v)-t^d • F w) ↔ Agree t l v w

theorem pivot {c t r : R} {d l : ℕ} {L : M →ₗ[R] M}
    {D E : M × M →ₗ[R] M × M} {F : M × M → M × M}
    (pr : Presents (diff c L) (frame r L) t (d+l)) (sf : Safe t d l (M × M))
    (fr : ∀ v, F v=frame r L v)
    (cy : ∀ v, D v=0 ↔ c • (v.1-L v.2)=0)
    (bd : ∀ w, ∃ q, E w=(L (c • q),c • q))
    (back : ∀ q, E (q,0)=(L (c • q),c • q)) : Pivot D E F t d l := by
  have same (x : M × M) : (∃ w, E w=x) ↔ ∃ w, diff c L w=x := by
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨q,hq⟩ := bd w
      exact ⟨(q,0),by rw [hq];change (L (c • (q-L 0)),c • (q-L 0))=_;rw [map_zero,sub_zero]⟩
    rintro ⟨w,rfl⟩
    exact ⟨_,back (w.1-L w.2)⟩
  have e : F=frame r L := funext fr
  rw [e]
  constructor
  · intro v;rw [cy,←pr.cycles]
    exact ⟨fun h => by change (L (c • (v.1-L v.2)),c • (v.1-L v.2))=(0,0);rw [h,map_zero],
      fun h => congrArg Prod.snd h⟩
  · intro v;rw [same,pr.boundary]
  intro v w;rw [same,read pr rfl sf]

variable {x y z u r c f : R}
def I (x y z u : R) := d x z (y^2-z*u^2)
def II (x y z u : R) := e x z (y^2-z*u^2)
def scaleI (f : R) := f • (LinearMap.id : R →ₗ[R] R)
def scaleM (r c : R) := mat r (-c) c r

theorem ipiv (h : x=z*f) (s : y^2-z*u^2=z*f^2) :
    (∀ v, I x y z u v=0 ↔ z • (v.1-scaleI f v.2)=0) ∧
    (∀ w, ∃ q, II x y z u w=(scaleI f (z • q),z • q)) ∧
    (∀ q, II x y z u (q,0)=(scaleI f (z • q),z • q)) := by
  rw [h]
  refine ⟨?_,?_,?_⟩
  · intro v
    change (z*f*v.1+ -(y^2-z*u^2)*v.2,-z*v.1+z*f*v.2)=((0:R),0) ↔ z*(v.1-f*v.2)=0
    rw [Prod.mk.injEq,s]
    exact ⟨fun h => by linear_combination -h.2,fun h => ⟨by linear_combination f*h,by linear_combination -h⟩⟩
  · intro w
    exact ⟨w.1+f*w.2,by ext <;> simp [II,e,mat,scaleI,s] <;> ring⟩
  intro q;ext <;> simp [II,e,mat,scaleI];ring

theorem mpiv (h : x=y*r) (s : z*u=y*c) (t : z*y=y*(r^2+c^2)) :
    (∀ v, md x y z u v=0 ↔ y • (v.1-scaleM r c v.2)=0) ∧
    (∀ w, ∃ q, me x y z u w=(scaleM r c (y • q),y • q)) ∧
    (∀ q, me x y z u (q,0)=(scaleM r c (y • q),y • q)) := by
  rw [h]
  refine ⟨?_,?_,?_⟩
  · intro v
    simp only [md,dm,LinearMap.coe_mk,AddHom.coe_mk,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,smul_eq_mul,scaleM,mat,neg_mul,s,t]
    constructor
    · rintro ⟨_,h1,h2⟩;exact ⟨by linear_combination -h1,by linear_combination -h2⟩
    rintro ⟨h1,h2⟩
    exact ⟨⟨by linear_combination r*h1+c*h2,by linear_combination -c*h1+r*h2⟩,
      by linear_combination -h1,by linear_combination -h2⟩
  · intro w
    refine ⟨(w.1.1+r*w.2.1+c*w.2.2,w.1.2+r*w.2.2-c*w.2.1),?_⟩
    ext <;> simp [me,scaleM,mat,dm,neg_mul,s,t] <;> ring
  intro q;ext <;> simp [me,scaleM,mat,dm,neg_mul,s] <;> ring

end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.pivot
#print axioms DFour.Odd.Vis.ipiv
#print axioms DFour.Odd.Vis.mpiv
