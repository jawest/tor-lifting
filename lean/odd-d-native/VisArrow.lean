import VisMaps
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders Shift
variable {R : Type*} [CommRing R] {x y z u t A B C : R}

theorem matrix (xa : x=z*A) (xb : x=y*B) (zc : z*u=y*C)
    (bc : B*u=C*A)
    (left : z*(y-A*B-C*u)=0) (right : y*(y-A*B-C*u)=0)
    (ta : y ∣ t*A) (tu : y ∣ t*u)
    (tb : z ∣ t*B) (tc : z ∣ t*C)
    (tail : ∀ p, z*p=0 → y ∣ t*p) :
    Silent x y z u t ↔ t*(y-A*B-C*u)=0 := by
  rw [silent]
  constructor
  · intro test
    have cy : d x z (y^2-z*u^2) (A,1)=0 := by
      apply Prod.ext
      · change x*A+ -(y^2-z*u^2)*1=0
        rw [xb,sq,sq,←mul_assoc z,zc]
        linear_combination -right
      · change -z*A+x*1=0
        rw [xa];ring
    obtain ⟨w,hw⟩ := test _ cy
    have p : x*w.1.1+(-z*u*w.1.2+z*y*w.2.1)=t*(-y*1) := congrArg (fun v => v.1.1) hw
    have q : x*w.2.1+(y*w.1.1+z*u*w.2.2)=t*(-A) := congrArg (fun v => v.2.1) hw
    have r : x*w.2.2+(y*w.1.2-z*u*w.2.1)=t*(u*1) := congrArg (fun v => v.2.2) hw
    linear_combination p-B*q+C*r-w.2.1*left-w.1.1*xb+w.1.2*zc+
      B*w.2.1*xa-C*w.2.2*xa+z*w.2.2*bc
  intro ok v hv
  have zv : z*(v.1-A*v.2)=0 := by
    have e : -z*v.1+x*v.2=0 := congrArg Prod.snd hv
    rw [xa] at e;linear_combination -e
  have dv : y ∣ t*v.1 := by
    rw [show t*v.1=t*(v.1-A*v.2)+t*A*v.2 by ring]
    exact dvd_add (tail _ zv) (dvd_mul_of_dvd_left ta _)
  obtain ⟨P,hp⟩ := dv
  obtain ⟨Q,hq⟩ := tu
  have kill (c : R) (h : z∣t*c) : t*c*(v.1-A*v.2)=0 := by
    obtain ⟨j,hj⟩ := h;rw [hj,mul_right_comm,zv,zero_mul]
  refine ⟨((-P,Q*v.2),(0,0)),?_⟩
  ext <;> simp [me,dm,rawF]
  · linear_combination -P*xb-Q*v.2*zc+B*hp+C*v.2*hq-kill B tb+v.2*ok
  · linear_combination Q*v.2*xb-P*zc-B*v.2*hq+C*hp-kill C tc+t*v.2*bc
  · linear_combination -hp
  linear_combination -v.2*hq
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.matrix
