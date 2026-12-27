import ShiftQuotient
import WideEndpoint
namespace DFour.Odd.Bare
noncomputable section
open Shift Wide Orders PowerSeries
variable {R : Type*} [CommRing R] {z p : R}

/-- psi is the opposite differential. At x=y=0 its image is the
same as that of phi. In applications p=z^(m+1). -/
def phi (p : R) : Four R →ₗ[R] Four R where
  toFun v := ((-p*v.1.2,p*v.1.1),(p*v.2.2,-p*v.2.1))
  map_add' v w := by ext <;> simp [mul_add]
  map_smul' c v := by ext <;> simp <;> ring

theorem specialize (z u : R) (v : Four R) :
    dm 0 z u v=phi (z*u) v := by ext <;> simp [dm,phi]

theorem periodic (h : p^2=0) (v : Four R) : phi p (phi p v)=0 := by
  ext <;> simp [phi,←mul_assoc,←sq,h]

theorem cyc (p : R) (v : Four R) :
    phi p v=0 ↔ p • v=0 := by
  simp [phi,Prod.ext_iff,and_comm,and_assoc,and_left_comm]

theorem bd (p : R) (v : Four R) :
    (∃ u, phi p u=v) ↔ ∃ w, v=p • w := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨((-u.1.2,u.1.1),(u.2.2,-u.2.1)),by ext <;> simp [phi]⟩
  rintro ⟨w,rfl⟩
  exact ⟨((w.1.2,-w.1.1),(-w.2.2,w.2.1)),by ext <;> simp [phi]⟩

def label (z : R) : Four R →ₗ[R] Four R where
  toFun := rawT z
  map_add' v w := by ext <;> simp [rawT,mul_add,add_comm]
  map_smul' c v := by ext <;> simp [rawT] <;> ring

theorem natural (z p : R) (v : Four R) :
    phi p (label z v)=label z (phi p v) := by
  ext <;> simp [label,phi,rawT] <;> ring

def onCycles (p z : R) : LinearMap.ker (phi p) →ₗ[R] LinearMap.ker (phi p) :=
  ((label z).comp (LinearMap.ker (phi p)).subtype).codRestrict _ (by
    intro v
    change phi p (label z v.val)=0
    rw [natural,show phi p v.val=0 from v.property,map_zero])

def action (p z : R) : hom1 (phi p) →ₗ[R] hom1 (phi p) :=
  Submodule.mapQ _ _ (onCycles p z) (by
    intro v hv
    change ∃ u, phi p u=v.val at hv
    obtain ⟨u,hu⟩ := hv
    change ∃ w, phi p w=label z v.val
    exact ⟨label z u,by rw [natural,hu]⟩)

theorem square_action (p z : R) (v : hom1 (phi p)) :
    action p z (action p z v)=z • v := by
  obtain ⟨w,rfl⟩ := (boundaries (phi p)).mkQ_surjective v
  change (boundaries (phi p)).mkQ (onCycles p z (onCycles p z w))=_
  rw [←map_smul]
  apply congrArg (boundaries (phi p)).mkQ
  exact Subtype.ext ((descent 0 z 0 0 w.val).2.1)

set_option maxHeartbeats 500000 in
theorem free (h : p=0) : ∃ E : Four R ≃ₗ[R] hom1 (phi p),
    ∀ v, E (label z v)=action p z (E v) := by
  subst p
  have zero (v : Four R) : phi (0:R) v=0 := (cyc _ _).mpr (zero_smul _ _)
  let f : Four R →ₗ[R] hom1 (phi (0:R)) :=
    (boundaries (phi (0:R))).mkQ.comp (LinearMap.id.codRestrict (LinearMap.ker (phi (0:R)))
      (fun v => zero v))
  have ker (v : Four R) : f v=0 → v=0 := by
    intro e
    unfold f at e
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at e
    change ∃ u, phi (0:R) u=v at e
    obtain ⟨u,rfl⟩ := e
    exact zero _
  have bij : Function.Bijective f := by
    constructor
    · intro u v eq
      exact sub_eq_zero.mp (ker _ (by rw [map_sub,eq,sub_self]))
    intro v
    obtain ⟨w,rfl⟩ := (boundaries (phi (0:R))).mkQ_surjective v
    exact ⟨w.val,rfl⟩
  exact ⟨LinearEquiv.ofBijective f bij,fun _ => rfl⟩

theorem reads_z (h : p=0) (c : R) :
    (∀ v, action p z (action p z v)=c • v) ↔ z=c := by
  obtain ⟨E,_⟩ := free (z:=z) h
  constructor
  · intro eq
    have e := eq (E ((1,0),(0,0)))
    rw [square_action,←map_smul,←map_smul,E.injective.eq_iff] at e
    simpa using congrArg (fun v => v.1.1) e
  rintro rfl
  exact square_action _ _

theorem invariant {d w : R} (h : d=0)
    (e : hom1 (phi p) ≃ₗ[R] hom1 (phi d))
    (eq : ∀ v, e (action p z v)=action d w (e v)) : w=z := by
  apply (reads_z h z).mp
  intro v
  obtain ⟨u,rfl⟩ := e.surjective v
  rw [←eq,←eq,square_action,map_smul]

end
end DFour.Odd.Bare
#print axioms DFour.Odd.Bare.specialize
#print axioms DFour.Odd.Bare.periodic
#print axioms DFour.Odd.Bare.cyc
#print axioms DFour.Odd.Bare.bd
#print axioms DFour.Odd.Bare.natural
#print axioms DFour.Odd.Bare.square_action
#print axioms DFour.Odd.Bare.free
#print axioms DFour.Odd.Bare.reads_z
#print axioms DFour.Odd.Bare.invariant
