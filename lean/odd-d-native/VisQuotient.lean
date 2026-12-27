import VisControls
namespace DFour.Odd.Vis
noncomputable section
open Shift
variable {R : Type*} [CommRing R]

def backward (y u : R) : Four R →ₗ[R] V R where
  toFun := rawG y u
  map_add' v w := by ext <;> simp [rawG] <;> ring
  map_smul' c v := by ext <;> simp [rawG]; ring

def twist (z : R) : Four R →ₗ[R] Four R where
  toFun := rawT z
  map_add' v w := by ext <;> simp [rawT] <;> ring
  map_smul' c v := by ext <;> simp [rawT] <;> ring

def gcy (x y z u : R) : mcy x y z u →ₗ[R] Cy x z (y^2-z*u^2) :=
  ((backward y u).comp (mcy x y z u).subtype).codRestrict _ (by
    intro v
    change d x z (y^2-z*u^2) (backward y u v.val)=0
    have h : backward y u (md x y z u v.val)=_ := (back_chain x y z u v.val).1
    rw [show md x y z u v.val=0 from v.property,map_zero] at h
    exact h.symm)

def tcy (x y z u : R) : mcy x y z u →ₗ[R] mcy x y z u :=
  ((twist z).comp (mcy x y z u).subtype).codRestrict _ (by
    intro v
    change md x y z u (twist z v.val)=0
    have h : twist z (md x y z u v.val)=_ := (back_chain x y z u v.val).2.2.1
    rw [show md x y z u v.val=0 from v.property,map_zero] at h
    exact h.symm)

def gh (x y z u : R) : mh x y z u →ₗ[R] H x z (y^2-z*u^2) :=
  Submodule.mapQ _ _ (gcy x y z u) (by
    intro v hv
    change ∃ w, me x y z u w=v.val at hv
    obtain ⟨w,hw⟩ := hv
    change ∃ w, e x z (y^2-z*u^2) w=rawG y u v.val
    exact ⟨rawG y u w,by rw [←hw,(back_chain x y z u _).2.1]⟩)

def th (x y z u : R) : mh x y z u →ₗ[R] mh x y z u :=
  Submodule.mapQ _ _ (tcy x y z u) (by
    intro v hv
    change ∃ w, me x y z u w=v.val at hv
    obtain ⟨w,hw⟩ := hv
    change ∃ w, me x y z u w=rawT z v.val
    exact ⟨rawT z w,by rw [←hw,(back_chain x y z u _).2.2.2]⟩)

variable {P Q P' Q' : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup P']
    [AddCommGroup Q'] [Module R P] [Module R Q] [Module R P'] [Module R Q']

def Route (f : P →ₗ[R] Q) (t : Q →ₗ[R] Q) (g : Q →ₗ[R] P) (L S D : R) :=
  ∀ v, ∃ p r s, f v=L • p ∧ t p=S • r ∧ g r=S • (D • s)

theorem carry {f : P →ₗ[R] Q} {t : Q →ₗ[R] Q} {g : Q →ₗ[R] P}
    {f' : P' →ₗ[R] Q'} {t' : Q' →ₗ[R] Q'} {g' : Q' →ₗ[R] P'}
    (a : P ≃ₗ[R] P') (b : Q ≃ₗ[R] Q')
    (hf : ∀ v, b (f v)=f' (a v)) (ht : ∀ v, b (t v)=t' (b v))
    (hg : ∀ v, a (g v)=g' (b v)) (L S D : R) :
    Route f t g L S D ↔ Route f' t' g' L S D := by
  constructor
  · intro H v
    obtain ⟨v,rfl⟩ := a.surjective v
    obtain ⟨p,r,s,h,k,m⟩ := H v
    exact ⟨b p,b r,a s,by rw [←hf,h,map_smul],by rw [←ht,k,map_smul],
      by rw [←hg,m,map_smul,map_smul]⟩
  intro H v
  obtain ⟨p,r,s,h,k,m⟩ := H (a v)
  obtain ⟨p,rfl⟩ := b.surjective p
  obtain ⟨r,rfl⟩ := b.surjective r
  obtain ⟨s,rfl⟩ := a.surjective s
  exact ⟨p,r,s,b.injective (by rw [hf,h,map_smul]),b.injective (by rw [ht,k,map_smul]),
    a.injective (by rw [hg,m,map_smul,map_smul])⟩

theorem cycles (x y z u t : R) (l q i : ℕ) (v : Cy x z (y^2-z*u^2))
    (p r : mcy x y z u) (s : Cy x z (y^2-z*u^2)) :
    let A := (Bd x z (y^2-z*u^2)).mkQ
    let B := (mbd x y z u).mkQ
    (fh x y z u (A v)=t^l • B p ∧ th x y z u (B p)=t^q • B r ∧
      gh x y z u (B r)=t^q • (t^i • A s)) ↔
    (∃ w, me x y z u w=rawF y u v.val-t^l • p.val) ∧
    (∃ w, me x y z u w=rawT z p.val-t^q • r.val) ∧
    (∃ w, II x y z u w=rawG y u r.val-t^q • (t^i • s.val)) := by
  intro A B
  change (B (fcy x y z u v)=t^l • B p ∧ B (tcy x y z u p)=t^q • B r ∧
     A (gcy x y z u r)=t^q • (t^i • A s)) ↔ _
  rw [←map_smul,←map_smul,←map_smul,←map_smul]
  rw [←sub_eq_zero (a:=B _),←sub_eq_zero (a:=B _),←sub_eq_zero (a:=A _)]
  rw [←map_sub,←map_sub,←map_sub]
  simp only [A,B,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

theorem quotient_route (x y z u t : R) (l q i : ℕ) :
    Relay x y z u t l q i ↔
    Route (fh x y z u) (th x y z u) (gh x y z u) (t^l) (t^q) (t^i) := by
  constructor
  · intro h v
    obtain ⟨v,rfl⟩ := (Bd x z (y^2-z*u^2)).mkQ_surjective v
    obtain ⟨p,r,s,hp,hr,hs,H⟩ := h v.val v.property
    exact ⟨_,_,_,(cycles x y z u t l q i v ⟨p,hp⟩ ⟨r,hr⟩ ⟨s,hs⟩).mpr H⟩
  intro h v hv
  obtain ⟨p,r,s,H⟩ := h ((Bd x z (y^2-z*u^2)).mkQ ⟨v,hv⟩)
  obtain ⟨p,rfl⟩ := (mbd x y z u).mkQ_surjective p
  obtain ⟨r,rfl⟩ := (mbd x y z u).mkQ_surjective r
  obtain ⟨s,rfl⟩ := (Bd x z (y^2-z*u^2)).mkQ_surjective s
  exact ⟨p.val,r.val,s.val,p.property,r.property,s.property,
    (cycles x y z u t l q i ⟨v,hv⟩ p r s).mp H⟩
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.carry
#print axioms DFour.Odd.Vis.cycles
#print axioms DFour.Odd.Vis.quotient_route
