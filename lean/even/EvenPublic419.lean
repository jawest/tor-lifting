import EvenRead419
import AToricPeriodicExact419

namespace EvenPublic419
open Matrix AToricPeriodicExact419 EvenMiddle419

variable {A R : Type*} [CommRing A] [CommRing R]
variable (x y z : A) (i : ℕ)
local notation "F" => rel x y (z^i) (z^i)
local notation "ι" => Ideal.Quotient.mk (Ideal.span {F})

def pairMap (f : Q F →+* R) (p : Q F × Q F) : Fin 2 → R := ![f p.1, f p.2]

/-- Specialization of both public coordinate differentials and of the ideal row.
The hypothesis on the ring map is just its domain. -/
theorem specialize (f : Q F →+* R) (p : Q F × Q F) :
    let X := f (ι x)
    let Y := f (ι y)
    let W := f (ι z)^i
    let v := pairMap x y z i f p
    pairMap x y z i f (lower x y (z^i) (z^i) p) = square X Y W *ᵥ v ∧
    pairMap x y z i f (upper x y (z^i) (z^i) p) = squareAdj X Y W *ᵥ v ∧
    f (aug x y (z^i) (z^i) p)=X*v 0+W*v 1 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · funext j;fin_cases j <;>
      simp [pairMap,lower,square,Matrix.mulVec,dotProduct,Fin.sum_univ_two]; ring
  · funext j;fin_cases j <;>
      simp [pairMap,upper,squareAdj,Matrix.mulVec,dotProduct,Fin.sum_univ_two]; ring
  simp [aug,pairMap]

/-- Factor any specialization satisfying the jet equation through the public relation. -/
def descend (f : A →+* R) (h : f x*f y=f z^(2*i)) : Q F →+* R :=
  Ideal.Quotient.lift _ f (by
    intro a ha
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,rel,map_sub,map_mul,map_mul,map_pow,h,mul_comm 2 i,pow_mul,pow_two,
      sub_self,zero_mul])

theorem descend_mk (f : A →+* R) (h : f x*f y=f z^(2*i)) (a : A) :
    descend x y z i f h (ι a)=f a := rfl

#print axioms specialize
#print axioms descend_mk
end EvenPublic419

