import VisQuotient
import AToricPeriodicExact419
namespace OddDerived
open DFour DFour.Orders DFour.Odd DFour.Odd.Vis AToricPeriodicExact419
noncomputable section
variable {R : Type} [CommRing R] {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P]

structure Red (g : R) (M P : Type) [AddCommGroup M] [Module R M] [AddCommGroup P] where
  red : M → P
  onto : Function.Surjective red
  ker : ∀ v, red v=0 ↔ ∃ w, v=g • w

def proj (g : R) : Red g R (Q g) where
  red := Ideal.Quotient.mk _
  onto := Ideal.Quotient.mk_surjective
  ker v := by rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton];rfl

variable {g : R}
def dbl (p : Red g M P) : Red g (M × M) (P × P) where
  red v := (p.red v.1,p.red v.2)
  onto := by
    rintro ⟨x,y⟩
    obtain ⟨v,rfl⟩ := p.onto x
    obtain ⟨w,rfl⟩ := p.onto y
    exact ⟨(v,w),rfl⟩
  ker := by
    rintro ⟨v,w⟩
    change (p.red v,p.red w)=(0,0) ↔ _
    rw [Prod.mk.injEq,p.ker,p.ker]
    exact ⟨fun ⟨⟨x,hx⟩,⟨y,hy⟩⟩ => ⟨(x,y),Prod.ext hx hy⟩,
      fun ⟨z,hz⟩ => ⟨⟨z.1,congrArg Prod.fst hz⟩,⟨z.2,congrArg Prod.snd hz⟩⟩⟩

theorem cancelMF [IsDomain R] [NoZeroSMulDivisors R M] (p : Red g M P) (hg : g≠0)
    (D E : M →ₗ[R] M) (d e : P → P) (hD : ∀ v, p.red (D v)=d (p.red v))
    (hE : ∀ v, p.red (E v)=e (p.red v))
    (fac : ∀ v, D (E v)=g • v ∧ E (D v)=g • v) (v : P) :
    d v=0 ↔ ∃ w, e w=v := by
  constructor
  · obtain ⟨v,rfl⟩ := p.onto v
    rw [←hD,p.ker]
    rintro ⟨w,hw⟩
    have eq := (fac v).2
    rw [hw,map_smul] at eq
    exact ⟨p.red w,by rw [←hE,smul_right_injective M hg eq]⟩
  rintro ⟨w,rfl⟩
  obtain ⟨w,rfl⟩ := p.onto w
  rw [←hE,←hD,p.ker]
  exact ⟨w,(fac w).1⟩

local instance pair {A : Type} [AddCommGroup A] [Module R A] [NoZeroSMulDivisors R A] :
    NoZeroSMulDivisors R (A × A) where
  eq_zero_or_eq_zero_of_smul_eq_zero := by
    intro c v h
    by_cases z : c=0
    · exact Or.inl z
    exact Or.inr (Prod.ext ((smul_eq_zero.mp (show c • v.1=0 from congrArg Prod.fst h)).resolve_left z)
      ((smul_eq_zero.mp (show c • v.2=0 from congrArg Prod.snd h)).resolve_left z))

variable [IsDomain R] (x z b : R)
local notation "π₀" => Ideal.Quotient.mk (Ideal.span {rel x x z b})

theorem exactI (hg : rel x x z b≠0) (v : V (Q (rel x x z b))) :
    (d (π₀ x) (π₀ z) (π₀ b) v=0 ↔ ∃ w,e (π₀ x) (π₀ z) (π₀ b) w=v) ∧
    (e (π₀ x) (π₀ z) (π₀ b) v=0 ↔ ∃ w,d (π₀ x) (π₀ z) (π₀ b) w=v) := by
  have eq : rel x x z b=x^2-z*b := by rw [rel,sq x]
  have h := combine_i π₀ x z b
  exact ⟨cancelMF (dbl (proj _)) hg (d x z b) (e x z b) _ _ (fun v => (h v).1)
    (fun v => (h v).2) (fun v => by rw [eq];exact factor x z b v) v,
    cancelMF (dbl (proj _)) hg (e x z b) (d x z b) _ _ (fun v => (h v).2)
      (fun v => (h v).1) (fun v => by rw [eq];exact (factor x z b v).symm) v⟩

theorem row (hx : Prime x) (hz : ¬ x ∣ z) (v : V (Q (rel x x z b))) :
    π₀ x*v.2+π₀ z*v.1=0 ↔ ∃ w,d (π₀ x) (π₀ z) (π₀ b) w=v := by
  change aug x x z b (v.2,v.1)=0 ↔ _
  rw [aug_exact _ _ _ _ hx hz]
  constructor
  · rintro ⟨⟨s,t⟩,h⟩
    refine ⟨(s,-t),?_⟩
    apply Prod.ext
    · simpa [d,mat,sub_eq_add_neg,lower] using congrArg Prod.snd h
    simpa [d,mat,sub_eq_add_neg,lower] using congrArg Prod.fst h
  rintro ⟨⟨s,t⟩,rfl⟩
  exact ⟨(s,-t),by ext <;> simp [d,mat,lower]⟩

variable (y u : R)
local notation "G" => rel x x z (y^2-z*u^2)
local notation "π₁" => Ideal.Quotient.mk (Ideal.span {G})
theorem exactM (hg : G≠0) (v : Four (Q G)) :
    (md (π₁ x) (π₁ y) (π₁ z) (π₁ u) v=0 ↔ ∃ w,me (π₁ x) (π₁ y) (π₁ z) (π₁ u) w=v) ∧
    (me (π₁ x) (π₁ y) (π₁ z) (π₁ u) v=0 ↔ ∃ w,md (π₁ x) (π₁ y) (π₁ z) (π₁ u) w=v) := by
  have eq : G=x^2-z*(y^2-z*u^2) := by rw [rel,sq x]
  have h := combine_map π₁ x y z u
  exact ⟨cancelMF (dbl (dbl (proj _))) hg (md x y z u) (me x y z u) _ _
    (fun v => (h v).1) (fun v => (h v).2) (fun v => by rw [eq];exact mf x y z u v) v,
    cancelMF (dbl (dbl (proj _))) hg (me x y z u) (md x y z u) _ _
      (fun v => (h v).2) (fun v => (h v).1) (fun v => by rw [eq];exact (mf x y z u v).symm) v⟩
end
end OddDerived
