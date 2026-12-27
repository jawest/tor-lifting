import AsymCore419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

variable {x y A B C X Y : R} (hx : x=B*X) (hy : y=A*Y)
include hx hy in
theorem arrow (ax : A ∣ x) (by' : B ∣ y) (full : A*(C-X*Y)=0)
    (l : R) (hX : A ∣ l*X) (hY : B ∣ l*Y) (ha : ∀ v, B*v=0 → A ∣ l*v) :
    ArrKill x y A B C l ↔ (B*(C-X*Y)) ∣ l*(C-X*Y) := by
  have s : C*A-y*X=0 := by linear_combination full-X*hy
  have e : C*B-x*Y=B*(C-X*Y) := by linear_combination -Y*hx
  constructor
  · intro h
    have hv : dif x y (C*A) B 0 (1,-X) = 0 := by
      rw [srcCycle hx by',s]
      simp
    have b := ((tgtBoundary hy ax _).mp (h _ hv)).1
    rw [e] at b
    change B*(C-X*Y) ∣ l*(C*1+0*(-X))+Y*(l*(0*1+1*(-X))) at b
    convert b using 1
    ring
  · intro h v hv
    have hw := ((srcCycle hx by' v).mp hv).2
    rw [tgtBoundary hy ax,e]
    change B*(C-X*Y) ∣ l*(C*v.1+0*v.2)+Y*(l*(0*v.1+1*v.2)) ∧ A ∣ l*(0*v.1+1*v.2)
    obtain ⟨a,ea⟩ := hX
    obtain ⟨b,eb⟩ := hY
    obtain ⟨d,ed⟩ := ha _ hw
    obtain ⟨q,eq⟩ := h
    refine ⟨⟨q*v.1,?_⟩,⟨d-a*v.1,?_⟩⟩
    · linear_combination v.1*eq+(v.2+X*v.1)*eb+b*hw
    · linear_combination ed-v.1*ea

include hx hy in
theorem lower (ax : A ∣ x) (by' : B ∣ y) (full : A*(C-X*Y)=0)
    (l : R) (h : ArrKill x y A B C l) : A ∣ l*X := by
  have s : C*A-y*X=0 := by linear_combination full-X*hy
  have hv : dif x y (C*A) B 0 (1,-X) = 0 := by
    rw [srcCycle hx by',s];simp
  have b := ((tgtBoundary hy ax _).mp (h _ hv)).2
  change A ∣ l*(0*1+1*(-X)) at b
  simpa using b

include hx in
theorem endpoint (by' : B ∣ y) (l : R) :
    EndKill x y (C*A) B l ↔
    (∀ p, (C*A-y*X)*p=0 → B ∣ l*p) ∧
    (∀ v, B*v=0 → (C*A-y*X) ∣ l*v) := by
  constructor
  · intro h
    constructor
    · intro p hp
      exact ((srcBoundary hx by' _).mp (h (p,-(X*p)) ((srcCycle hx by' _).mpr
        ⟨hp,by simp⟩))).1
    · intro v hv
      have b := ((srcBoundary hx by' _).mp (h (0,v) ((srcCycle hx by' _).mpr
        ⟨by simp,by simpa using hv⟩))).2
      change (C*A-y*X) ∣ l*v+X*(l*0) at b
      simpa using b
  · rintro ⟨a,b⟩ v hv
    obtain ⟨e,f⟩ := (srcCycle hx by' _).mp hv
    apply (srcBoundary hx by' _).mpr
    refine ⟨a _ e,?_⟩
    change (C*A-y*X) ∣ l*v.2+X*(l*v.1)
    rw [mul_left_comm X l,←mul_add]
    exact b _ f

end Asym419
