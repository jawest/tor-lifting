import OddFrame419
import OddLengthSeven419

noncomputable section
namespace OddBridge419
open CategoryTheory CategoryTheory.Limits
open AToricScalar419 OddCentral419 OddThreshold419
set_option maxHeartbeats 650000

universe u
variable {R : Type u} [CommRing R]

theorem arrow_test (p X Y a : R) :
    (∀ w : F R, mat (diag 0 p) w = 0 →
      ∃ v : F R, mat (diag 0 (-p)) v = a • mat !![p-X*Y,Y;-X,1] w) ↔
      checkedKills p X Y p a := by
  have cyc (w : F R) : mat (diag 0 p) w = 0 ↔ p*w.2=0 := by
    change ((0:R)*w.1+0*w.2,0*w.1+p*w.2) = ((0:R),0) ↔ _
    simp
  have eqv (v w : F R) :
      mat (diag 0 (-p)) v = a • mat !![p-X*Y,Y;-X,1] w ↔
      0 = a*((p-X*Y)*w.1+Y*w.2) ∧ -p*v.2 = a*(-X*w.1+w.2) := by
    change ((0:R)*v.1+0*v.2,0*v.1+(-p)*v.2) =
      (a*((p-X*Y)*w.1+Y*w.2),a*(-X*w.1+1*w.2)) ↔ _
    simp
  constructor
  · intro h u v hv
    obtain ⟨b,hb⟩ := h (u,v) ((cyc (u,v)).mpr hv)
    obtain ⟨h₁,h₂⟩ := (eqv b (u,v)).mp hb
    exact ⟨h₁.symm, -b.2, h₂.symm.trans (by ring)⟩
  · intro h w hw
    obtain ⟨h₁,b,hb⟩ := h w.1 w.2 ((cyc w).mp hw)
    exact ⟨(0,-b),(eqv _ w).mpr ⟨h₁.symm,by change -p*(-b) = _;rw [hb];ring⟩⟩

theorem source_test (p a : R) :
    (∀ w : F R, mat (diag 0 p) w = 0 →
      ∃ v : F R, mat (diag p 0) v = a • (𝟙 (F R)) w) ↔ p ∣ a := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h (1,0) (by
      change ((0:R)*1+0*0,0*1+p*0)=((0:R),0)
      simp)
    have e := congrArg Prod.fst hv
    change p*v.1+0*v.2=a*1 at e
    exact ⟨v.1,by simpa using e.symm⟩
  · rintro ⟨c,rfl⟩ w hw
    have h := congrArg Prod.snd hw
    change (0:R)*w.1+p*w.2=0 at h
    simp only [zero_mul,zero_add] at h
    refine ⟨(c*w.1,0),?_⟩
    change (p*(c*w.1)+0*0,(0:R)*(c*w.1)+0*0) = (p*c*w.1,p*c*w.2)
    simp only [zero_mul,add_zero,←mul_assoc]
    rw [mul_comm p c,mul_assoc c p w.2,h,mul_zero]

end OddBridge419

