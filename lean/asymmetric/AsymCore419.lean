import AToricPlateauVal419
import AToricAdjacentChain419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

def EndKill (x y a b l : R) :=
  ∀ v : F R, dif x y a b 0 v = 0 → ∃ p : F R, dif x y a b 1 p = l • v

def ArrKill (x y A B C l : R) :=
  ∀ v : F R, dif x y (C*A) B 0 v = 0 →
    ∃ p : F R, dif x y A (C*B) 1 p = l • dg C 1 v

theorem swap (x y a b l : R) :
    EndKill x y a b l → EndKill y x b a l := by
  intro h v hv
  change (-b*v.1+ -x*v.2,y*v.1+a*v.2)=((0:R),0) at hv
  have h₁ : -b*v.1+ -x*v.2=0 := congrArg Prod.fst hv
  have h₂ : y*v.1+a*v.2=0 := congrArg Prod.snd hv
  obtain ⟨p,hp⟩ := h (v.2,v.1) (by
    change (-a*v.2+ -y*v.1,x*v.2+b*v.1)=((0:R),0)
    apply Prod.ext
    · dsimp;linear_combination -h₂
    · dsimp;linear_combination -h₁)
  have p₁ : b*p.1+y*p.2=l*v.2 := congrArg Prod.fst hp
  have p₂ : -x*p.1+ -a*p.2=l*v.1 := congrArg Prod.snd hp
  refine ⟨(-p.2,-p.1),?_⟩
  change (a*(-p.2)+x*(-p.1),-y*(-p.2)+ -b*(-p.1))=(l*v.1,l*v.2)
  apply Prod.ext
  · dsimp;linear_combination p₂
  · dsimp;linear_combination p₁

variable {x y A B C X Y : R} (hx : x=B*X) (hy : y=A*Y)
local notation "D₀" => C-X*Y

include hx in
theorem srcCycle (by' : B ∣ y) (v : F R) :
    dif x y (C*A) B 0 v = 0 ↔
      (C*A-y*X)*v.1=0 ∧ B*(v.2+X*v.1)=0 := by
  obtain ⟨b,hb⟩ := by'
  change (-(C*A)*v.1+ -y*v.2,x*v.1+B*v.2)=((0:R),0) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨e,f⟩
    exact ⟨by linear_combination -e-b*f+b*v.1*hx-(v.2+X*v.1)*hb,
      by linear_combination f-v.1*hx⟩
  · rintro ⟨e,f⟩
    exact ⟨by linear_combination -e-b*f-(v.2+X*v.1)*hb,
      by linear_combination f+v.1*hx⟩

include hx in
theorem srcBoundary (by' : B ∣ y) (v : F R) :
    (∃ p : F R, dif x y (C*A) B 1 p=v) ↔
      B ∣ v.1 ∧ (C*A-y*X) ∣ v.2+X*v.1 := by
  obtain ⟨b,hb⟩ := by'
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨⟨p.1+b*p.2,?_⟩,⟨-p.2,?_⟩⟩
    · change B*p.1+y*p.2=B*(p.1+b*p.2)
      linear_combination p.2*hb
    · change -x*p.1+ -(C*A)*p.2+X*(B*p.1+y*p.2)=(C*A-y*X)*(-p.2)
      linear_combination -p.1*hx
  · rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩
    refine ⟨(c+b*d,-d),?_⟩
    change (B*(c+b*d)+y*(-d),-x*(c+b*d)+ -(C*A)*(-d))=(v.1,v.2)
    apply Prod.ext
    · dsimp;linear_combination -hc-d*hb
    · dsimp;linear_combination -hd+X*hc-(c+b*d)*hx+X*d*hb

include hy in
theorem tgtBoundary (ax : A ∣ x) (v : F R) :
    (∃ p : F R, dif x y A (C*B) 1 p=v) ↔
      (C*B-x*Y) ∣ v.1+Y*v.2 ∧ A ∣ v.2 := by
  obtain ⟨a,ha⟩ := ax
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨⟨p.1,?_⟩,⟨-a*p.1-p.2,?_⟩⟩
    · change C*B*p.1+y*p.2+Y*(-x*p.1+ -A*p.2)=(C*B-x*Y)*p.1
      linear_combination p.2*hy
    · change -x*p.1+ -A*p.2=A*(-a*p.1-p.2)
      linear_combination -p.1*ha
  · rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩
    refine ⟨(c,-d-a*c),?_⟩
    change (C*B*c+y*(-d-a*c),-x*c+ -A*(-d-a*c))=(v.1,v.2)
    apply Prod.ext
    · dsimp;linear_combination -hc+Y*hd+Y*c*ha-(d+a*c)*hy
    · dsimp;linear_combination -hd-c*ha

end Asym419
