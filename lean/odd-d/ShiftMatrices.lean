import ShiftFrame

namespace DFour.Odd.Shift
noncomputable section
variable {R : Type*} [CommRing R]

def f (a b h k : R) (v : V R) : Four R :=
  ((-k*v.2,b*v.1),(-h*v.1,a*v.2))
def g (a b h k : R) (w : Four R) : V R :=
  (a*w.1.2-k*w.2.1,-h*w.1.1+b*w.2.2)
def tau (b h j : R) (w : Four R) : Four R :=
  ((b*w.1.2-j*w.2.1,b*w.1.1+j*w.2.2),(-h*w.1.1+b*w.2.2,h*w.1.2+b*w.2.1))

def iFrame (P h : R) := frame (P*h) (0 : R →ₗ[R] R)
def mFrame (S b h : R) := frame (S*h) (mat 0 (-(S*b)) (S*b) 0)

def di (y z u : R) (v : V R) : V R := ((y^2-z*u^2)*v.2,z*v.1)
def dm (y z u : R) (w : Four R) : Four R :=
  ((-z*u*w.1.2+z*y*w.2.1,z*u*w.1.1+z*y*w.2.2),
   (y*w.1.1+z*u*w.2.2,y*w.1.2-z*u*w.2.1))

theorem commute (y z u : R) (v : V R) (w : Four R) :
    rawF y u (di y z u v)=dm y z u (rawF y u v) ∧
    rawG y u (dm y z u w)=di y z u (rawG y u w) ∧
    rawT z (dm y z u w)=dm y z u (rawT z w) := by
  refine ⟨?_,?_,?_⟩ <;> ext <;> simp [di,dm,rawF,rawG,rawT] <;> ring

theorem normalize {y z u B : R} (hv : y^2-z*u^2=0)
    (ht : y*B=z*u) (hv' : z*y=B*(z*u)) :
    di y z u=(diff z (0 : R →ₗ[R] R) : V R → V R) ∧
    dm y z u=(diff y (mat 0 (-B) B 0) : Four R → Four R) := by
  constructor
  · funext v;ext <;> simp [di,diff,hv]
  funext w
  change _ = (mat 0 (-B) B 0 (y • (w.1-mat 0 (-B) B 0 w.2)),y • (w.1-mat 0 (-B) B 0 w.2))
  have hz : z*y=B*(y*B) := by rw [ht,hv']
  ext <;> simp [dm,mat]
  · linear_combination w.1.2*ht+w.2.1*hz
  · linear_combination -w.1.1*ht+w.2.2*hz
  · linear_combination -w.2.2*ht
  · linear_combination w.2.1*ht

theorem transport {a b h k j A U : R} (hu : a*b+h*k=U) (ha : b^2+h*j=A)
    (P S : R) (v : V R) (w : Four R) :
    rawF (P*S*U) (P*a) (iFrame P h v)=mFrame S b h (P • f a b h k v) ∧
    rawG (P*S*U) (P*a) (mFrame S b h w)=iFrame P h (S • g a b h k w) ∧
    rawT (S^2*A) (mFrame S b h w)=mFrame S b h (S • tau b h j w) := by
  rw [←hu,←ha]
  refine ⟨?_,?_,?_⟩ <;> ext <;>
    simp [rawF,rawG,rawT,iFrame,mFrame,frame,mat,f,g,tau] <;> ring

theorem loop {a b h k j A U : R} (hu : a*b+h*k=U) (ha : b^2+h*j=A)
    (hj : a*j=b*k) (v : V R) (w : Four R) :
    g a b h k (f a b h k v)=U • v ∧ tau b h j (tau b h j w)=A • w ∧
    g a b h k (tau b h j (f a b h k v))=mat 0 (-(k*U)) (-(h*A)) 0 v := by
  rw [←hu,←ha]
  refine ⟨?_,?_,?_⟩
  · ext <;> simp [f,g] <;> ring
  · ext <;> simp [tau] <;> ring
  ext <;> simp [f,tau,g,mat]
  · linear_combination a*v.2*hj
  ring

theorem square {A L h k U : R} (e : k*U=h*L) (v : V R) :
    mat 0 (-(k*U)) (-(h*A)) 0 v=h • mat 0 (-L) (-A) 0 v ∧
    mat 0 (-L) (-A) 0 (mat 0 (-L) (-A) 0 v)=(A*L) • v := by
  rw [e]
  constructor <;> ext <;> simp [mat] <;> ring

end
end DFour.Odd.Shift
#print axioms DFour.Odd.Shift.commute
#print axioms DFour.Odd.Shift.normalize
#print axioms DFour.Odd.Shift.transport
#print axioms DFour.Odd.Shift.loop
#print axioms DFour.Odd.Shift.square
