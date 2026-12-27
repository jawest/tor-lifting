import NDExact
import NDScalar
namespace OddDerived
open DFour DFour.Odd DFour.Odd.Vis CategoryTheory AToricPeriodicExact419
noncomputable section
variable {R : Type} [CommRing R]

structure Good (x y z u : R) : Prop where
  i : ∀ v : V R, (I x y z u v=0 ↔ ∃ w, II x y z u w=v) ∧
    (II x y z u v=0 ↔ ∃ w, I x y z u w=v)
  m : ∀ v : Four R, (md x y z u v=0 ↔ ∃ w, me x y z u w=v) ∧
    (me x y z u v=0 ↔ ∃ w, md x y z u w=v)
  r : ∀ v : V R, x*v.2+z*v.1=0 ↔ ∃ w, I x y z u w=v

section
variable [IsDomain R] (x y z u : R)
local notation "G" => rel x x z (y^2-z*u^2)
local notation "π₀" => Ideal.Quotient.mk (Ideal.span {G})
theorem good (hf : G≠0) (hx : Prime x) (hz : ¬x ∣ z) :
    Good (π₀ x) (π₀ y) (π₀ z) (π₀ u) := by
  have ei := exactI x z _ hf
  have er := row x z (y^2-z*u^2) hx hz
  simp only [map_sub,map_mul,map_pow] at ei er
  exact ⟨ei,exactM x z y u hf,er⟩
end

abbrev I₁ (x z : R) := Ideal.span ({x,z} : Set R)
abbrev M₂ (x y z u : R) := Four R ⧸ LinearMap.range (md x y z u)

def aug (x z : R) : V R →ₗ[R] I₁ x z where
  toFun v := ⟨x*v.2+z*v.1,Ideal.mem_span_pair.mpr ⟨v.2,v.1,by ring⟩⟩
  map_add' v w := by apply Subtype.ext; simp;ring
  map_smul' c v := by apply Subtype.ext; simp [smul_eq_mul];ring

theorem row_order (x z s t : R) : (aug x z (t,s)).val=x*s+z*t := rfl

theorem onto (x z : R) : Function.Surjective (aug x z) := by
  rintro ⟨v,h⟩
  obtain ⟨s,t,eq⟩ := Ideal.mem_span_pair.mp h
  exact ⟨(t,s),Subtype.ext (by change x*s+z*t=v;linear_combination eq)⟩

namespace Good
variable {x y z u : R} (h : Good x y z u)
include h in
theorem kernel (v : V R) : aug x z v=0 ↔ ∃ w, I x y z u w=v := by
  rw [←h.r]
  exact ⟨fun eq => congrArg Subtype.val eq,fun eq => Subtype.ext eq⟩

def left (_h : Good x y z u) : Period R where
  V := Two R
  M := ModuleCat.of R (I₁ x z)
  d := ModuleCat.ofHom (I x y z u)
  e := ModuleCat.ofHom (II x y z u)
  aug := ModuleCat.ofHom (aug x z)
  pr := ModuleCat.projective_of_free
    ((Basis.singleton (PUnit : Type) R).prod (Basis.singleton (PUnit : Type) R))
  de v := (_h.i v).1
  ed v := (_h.i v).2
  ex v := _h.kernel v
  onto := OddDerived.onto x z

def right (_h : Good x y z u) : Period R where
  V := Quad R
  M := ModuleCat.of R (M₂ x y z u)
  d := ModuleCat.ofHom (md x y z u)
  e := ModuleCat.ofHom (me x y z u)
  aug := ModuleCat.ofHom (LinearMap.range (md x y z u)).mkQ
  pr := by
    let e := (Basis.singleton (PUnit : Type) R).prod (Basis.singleton (PUnit : Type) R)
    exact ModuleCat.projective_of_free (e.prod e)
  de v := (_h.m v).1
  ed v := (_h.m v).2
  ex v := Submodule.Quotient.mk_eq_zero _
  onto := (LinearMap.range (md x y z u)).mkQ_surjective

def forward : h.left.Map h.right where
  a := ModuleCat.ofHom (arrow y u)
  hd := by apply ModuleCat.hom_ext;apply LinearMap.ext;exact fun v => (chain_f x y z u v).1.symm
  he := by apply ModuleCat.hom_ext;apply LinearMap.ext;exact fun v => (chain_f x y z u v).2.symm

def back : h.right.Map h.left where
  a := ModuleCat.ofHom (backward y u)
  hd := by apply ModuleCat.hom_ext;apply LinearMap.ext;exact fun v => (back_chain x y z u v).1.symm
  he := by apply ModuleCat.hom_ext;apply LinearMap.ext;exact fun v => (back_chain x y z u v).2.1.symm

def tau : h.right.Map h.right where
  a := ModuleCat.ofHom (twist z)
  hd := by apply ModuleCat.hom_ext;apply LinearMap.ext;exact fun v => (back_chain x y z u v).2.2.1.symm
  he := by apply ModuleCat.hom_ext;apply LinearMap.ext;exact fun v => (back_chain x y z u v).2.2.2.symm

abbrev out (x y z u : R) := (LinearMap.range (md x y z u)).mkQ

theorem on_generators (v : V R) (w : Four R) :
    h.forward.base (aug x z v)=out x y z u (rawF y u v) ∧
    h.back.base (out x y z u w)=aug x z (rawG y u w) ∧
    h.tau.base (out x y z u w)=out x y z u (rawT z w) := by
  exact ⟨DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h.forward.comm) v,
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h.back.comm) w,
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h.tau.comm) w⟩
end Good
end
end OddDerived
