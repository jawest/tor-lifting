import D4Arrow
namespace DFour.Odd
noncomputable section
variable {R : Type*} [CommRing R]

/-- In the application rho=i z^(m-1), i^2=-1. -/
def h (y z rho : R) := y^2+z*rho^2
def kd (x y z rho : R) := mat (x+z*rho) (-(z*y)) (-y) (x-z*rho)
def ke (x y z rho : R) := mat (x-z*rho) (z*y) y (x+z*rho)
def out (y rho : R) := mat 0 y 1 rho
def back (y rho : R) := mat (-rho) y 1 0

theorem spin_factor (x y z rho : R) (v : V R) :
    kd x y z rho (ke x y z rho v)=(x^2-z*h y z rho) • v ∧
    ke x y z rho (kd x y z rho v)=(x^2-z*h y z rho) • v := by
  constructor <;> apply Prod.ext <;> simp [kd,ke,h,mat] <;> ring

theorem spin_arrows (x y z rho : R) (v : V R) :
    out y rho (d x z (h y z rho) v) = kd x y z rho (out y rho v) ∧
    out y rho (e x z (h y z rho) v) = ke x y z rho (out y rho v) ∧
    back y rho (kd x y z rho v) = d x z (h y z rho) (back y rho v) ∧
    back y rho (ke x y z rho v) = e x z (h y z rho) (back y rho v) ∧
    cross z (kd x y z rho v) = kd x y z (-rho) (cross z v) ∧
    cross z (ke x y z rho v) = ke x y z (-rho) (cross z v) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Prod.ext <;>
    simp [kd,ke,h,d,e,out,back,cross,mat] <;> ring

theorem spin_generators (x y z rho : R) (eq : x^2=z*h y z rho) (v : V R) :
    z*gen (x+z*rho) y (out y rho v)=(x+z*rho)*gen x z v ∧
    y*gen x z (back y rho v)=(x-z*rho)*gen (x+z*rho) y v ∧
    y*gen (x-z*rho) y (cross z v)=(x-z*rho)*gen (x+z*rho) y v := by
  unfold h at eq
  refine ⟨?_,?_,?_⟩ <;> simp [gen,out,back,cross,mat] <;> linear_combination -v.2*eq

theorem spin_opposites (y z rho : R) (v : V R) :
    back y rho (out y rho v)=y • v ∧ out y rho (back y rho v)=y • v ∧
    cross z (cross z v)=z • v := by
  refine ⟨?_,?_,?_⟩ <;> apply Prod.ext <;> simp [out,back,cross,mat]
  ring

theorem spin_loop (y z rho : R) (v : V R) :
    back y (-rho) (cross z (out y rho v))=mat (z*rho) (h y z rho) z (z*rho) v := by
  apply Prod.ext <;> simp [h,back,out,cross,mat] <;> ring

/-- Squaring the traceless part of the normalized loop. -/
theorem read_square (d u v : R) (w : V R) :
    let L := mat d (-u) (-v) d
    L (L w-d • w) - d • (L w-d • w)=(u*v) • w := by
  intro L
  apply Prod.ext <;> simp [L,mat] <;> ring

/-- The common D5 window with an arbitrary first-order parameter t. -/
def block (i c t : R) := mat i (-(2*c*t)) (-t) i

theorem window (i c t : R) (ii : i^2= -1) (nil : t^2=0) (v : V R) :
    block (-i) c t (block i c t v)=v ∧
    block i c t (block (-i) c t (block i c t v))=block i c t v := by
  have main : block (-i) c t (block i c t v)=v := by
    apply Prod.ext <;> simp [block,mat]
    · linear_combination -v.1*ii + (2*c*v.1)*nil
    · linear_combination -v.2*ii + (2*c*v.2)*nil
  exact ⟨main,congrArg (block i c t) main⟩

theorem square_digit (c : R) (v : V R) :
    block 0 c 1 (block 0 c 1 v)=(2*c) • v := by
  apply Prod.ext <;> simp [block,mat]
def pivot (a t : R) := mat a t 0 (-1)

/-- At x=0 in the saturated range. No division in the truncated ring. -/
theorem pivot_differentials (y z rho B t : R)
    (ht : t*y=z*rho) (hy : y*B=0) (hk : z*y+t*(z*rho)=0) (v : V R) :
    kd 0 y z rho (pivot B t v) = 0 ∧
    ke 0 y z rho v=pivot B t (0,-y*v.1-z*rho*v.2) := by
  have hb : z*rho*B=0 := by rw [←ht,mul_assoc,hy,mul_zero]
  constructor
  · apply Prod.ext
    · change (0+z*rho)*(B*v.1+t*v.2)+ -(z*y)*(0*v.1+(-1)*v.2)=0
      linear_combination v.1*hb+v.2*hk
    change -y*(B*v.1+t*v.2)+(0-z*rho)*(0*v.1+(-1)*v.2)=0
    linear_combination -v.1*hy-v.2*ht
  apply Prod.ext <;> simp [ke,pivot,mat]
  · linear_combination v.1*ht+v.2*hk
  ring

/-- Exact change of representatives before reducing the output mod
the relevant boundaries. A=T^(N-a), B=T^(N-b), t=z*rho/y. -/
theorem pivot_maps (y z rho A B t P Q R' S U : R)
    (hp : B*P=t*A) (hq : B*Q=y+t*rho)
    (hr : A*R'=rho*B) (hs : A*S=y+t*rho) (hu : B*U=z+t^2)
    (v : V R) :
    out y rho (pivot A 0 v)=pivot B t (mat P (-Q) (-A) rho v) ∧
    back y rho (pivot B t v)=pivot A 0 (mat (-R') (-S) (-B) (-t) v) ∧
    cross z (pivot B t v)=pivot B (-t) (mat (-t) (-U) (-B) (-t) v) := by
  refine ⟨?_,?_,?_⟩
  · apply Prod.ext
    · change 0*(A*v.1+0*v.2)+y*(0*v.1+(-1)*v.2)=
        B*(P*v.1+ -Q*v.2)+t*(-A*v.1+rho*v.2)
      linear_combination -v.1*hp+v.2*hq
    simp [out,mat,pivot];ring
  · apply Prod.ext
    · change -rho*(B*v.1+t*v.2)+y*(0*v.1+(-1)*v.2)=
        A*(-R'*v.1+ -S*v.2)+0*(-B*v.1+ -t*v.2)
      linear_combination v.1*hr+v.2*hs
    simp [back,mat,pivot];ring
  apply Prod.ext
  · change 0*(B*v.1+t*v.2)+z*(0*v.1+(-1)*v.2)=
      B*(-t*v.1+ -U*v.2)+ -t*(-B*v.1+ -t*v.2)
    linear_combination v.2*hu
  simp [cross,mat,pivot];ring

theorem pivot_loop (y z rho A H : R) (hh : A*H=h y z rho) (v : V R) :
    back y (-rho) (cross z (out y rho (pivot A 0 v)))=
      pivot A 0 (mat (z*rho) (-H) (-(z*A)) (z*rho) v) := by
  rw [spin_loop,←hh]
  apply Prod.ext <;> simp [pivot,mat] <;> ring


end
end DFour.Odd



#print axioms DFour.Odd.spin_factor
#print axioms DFour.Odd.spin_arrows
#print axioms DFour.Odd.spin_generators
#print axioms DFour.Odd.spin_opposites
#print axioms DFour.Odd.spin_loop
#print axioms DFour.Odd.read_square
#print axioms DFour.Odd.window
#print axioms DFour.Odd.square_digit
#print axioms DFour.Odd.pivot_differentials
#print axioms DFour.Odd.pivot_maps
#print axioms DFour.Odd.pivot_loop
