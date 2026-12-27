import OddFrame419
import OddLengthSeven419

noncomputable section
namespace OddSeries419
open OddBridge419 (mat)
open CategoryTheory CategoryTheory.Limits
open AToricScalar419 OddCentral419 OddThreshold419
set_option maxHeartbeats 650000

universe u
variable {R : Type u} [CommRing R]

theorem central_test (p X Y Z a : R) :
    (∀ w : F R, mat (diag 0 p) w = 0 →
      ∃ v : F R, mat (diag 0 (-p)) v = a • mat !![Z-X*Y,Y;-X,1] w) ↔
      checkedKills p X Y Z a := by
  have cyc (w : F R) : mat (diag 0 p) w = 0 ↔ p*w.2=0 := by
    change ((0:R)*w.1+0*w.2,0*w.1+p*w.2) = ((0:R),0) ↔ _
    simp
  have eqv (v w : F R) :
      mat (diag 0 (-p)) v = a • mat !![Z-X*Y,Y;-X,1] w ↔
      0 = a*((Z-X*Y)*w.1+Y*w.2) ∧ -p*v.2 = a*(-X*w.1+w.2) := by
    change ((0:R)*v.1+0*v.2,0*v.1+(-p)*v.2) =
      (a*((Z-X*Y)*w.1+Y*w.2),a*(-X*w.1+1*w.2)) ↔ _
    simp
  constructor
  · intro h u v hv
    obtain ⟨b,hb⟩ := h (u,v) ((cyc (u,v)).mpr hv)
    obtain ⟨h₁,h₂⟩ := (eqv b (u,v)).mp hb
    exact ⟨h₁.symm, -b.2, h₂.symm.trans (by ring)⟩
  · intro h w hw
    obtain ⟨h₁,b,hb⟩ := h w.1 w.2 ((cyc w).mp hw)
    exact ⟨(0,-b),(eqv _ w).mpr ⟨h₁.symm,by change -p*(-b) = _;rw [hb];ring⟩⟩

end OddSeries419
