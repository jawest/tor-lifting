import VisMaps
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders Shift
variable {R : Type*} [CommRing R] {A U W a b B D k j h : R}

def IF (P h D : R) (v : V R) : V R := (P*(h*v.1+D*v.2),v.2)
def MF (S h B b : R) (w : Four R) : Four R :=
  ((S*(h*w.1.1+B*w.2.1-b*w.2.2),S*(h*w.1.2+b*w.2.1+B*w.2.2)),w.2)
def fm (a b B D h k : R) (v : V R) : Four R :=
  ((B*v.1-k*v.2,b*v.1),(-h*v.1-D*v.2,a*v.2))
def gm (a b B D h k : R) (w : Four R) : V R :=
  (D*w.1.1+a*w.1.2-k*w.2.1,-h*w.1.1-B*w.2.1+b*w.2.2)
def tm (b B h j : R) (w : Four R) : Four R :=
  ((B*w.1.1+b*w.1.2-j*w.2.1,b*w.1.1-B*w.1.2+j*w.2.2),
   (-h*w.1.1-B*w.2.1+b*w.2.2,h*w.1.2+b*w.2.1+B*w.2.2))

structure Laws (A U W a b B D k j h : R) : Prop where
  x : A*D=W
  y : U*B=W
  s : A*a=U*b
  cross : b*D=B*a
  rel : U=B*D+b*a+h*k
  sq : A=B^2+b^2+h*j
  t : j*a=b*k
  v : j*D=B*k

theorem moved (c : Laws A U W a b B D k j h) (P S : R) (v : V R) (w : Four R) :
    rawF (P*S*U) (P*a) (IF P h D v)=MF S h B b (P • fm a b B D h k v) ∧
    rawG (P*S*U) (P*a) (MF S h B b w)=IF P h D (S • gm a b B D h k w) ∧
    rawT (S^2*A) (MF S h B b w)=MF S h B b (S • tm b B h j w) := by
  rw [c.rel,c.sq]
  refine ⟨?_,?_,?_⟩ <;> ext <;> simp [rawF,rawG,rawT,IF,MF,fm,gm,tm] <;>
    first | ring1 | linear_combination P*S*v.2*c.cross |
    linear_combination -P*S*v.2*c.cross | linear_combination P*S*w.2.2*c.cross |
    linear_combination -P*S*w.2.2*c.cross

theorem moved_loop (c : Laws A U W a b B D k j h) (v : V R) :
    gm a b B D h k (tm b B h j (fm a b B D h k v))=
      mat W (-(k*U)) (-(h*A)) (-W) v := by
  have e : tm b B h j (fm a b B D h k v)=((A*v.1,0),(U*v.2,0)) := by
    rw [c.rel,c.sq]
    ext <;> simp [tm,fm]
    · linear_combination v.2*c.v
    · linear_combination v.2*c.t
    · ring
    linear_combination -v.2*c.cross
  rw [e]
  ext <;> simp [gm,mat]
  · linear_combination v.1*c.x
  linear_combination -v.2*c.y

theorem laws_of {L : R} (ua : IsUnit A) (uu : IsUnit U) (tie : A*(U^2-A*a^2)-W^2=h*L) :
    ∃ b B D k j, Laws A U W a b B D k j h ∧ A*(k*U)=L := by
  obtain ⟨r,hr⟩ := ua.exists_right_inv
  obtain ⟨s,hs⟩ := uu.exists_right_inv
  refine ⟨A*a*s,W*s,W*r,L*r*s,L*s^2,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · linear_combination W*hr
  · linear_combination W*hs
  · linear_combination -A*a*hs
  · linear_combination a*s*W*hr
  · linear_combination r*s*tie - U*hs + s*(A*a^2-U^2)*hr
  · linear_combination s^2*tie-A*(U*s+1)*hs
  · linear_combination -L*s^2*a*hr
  · ring
  linear_combination L*hr + L*A*r*hs
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.moved
#print axioms DFour.Odd.Vis.moved_loop
#print axioms DFour.Odd.Vis.laws_of
