import EvenMatrix419
import AToricPeriodicBundle419

namespace EvenWire419
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricScalar419 EvenBase419 EvenMatrix419
open CategoryTheory EvenMiddle419
set_option maxHeartbeats 550000
universe u
variable {A S : Type u} [CommRing A] [IsDomain A] [CommRing S] (x y a : A)
local notation "R" => Q (rel x y a a)
local notation "π" => Ideal.Quotient.mk (Ideal.span {rel x y a a})
variable (hf : rel x y a a ≠ 0) (hx : Prime x) (ha : ¬ x ∣ a)
variable (f : Q (rel x y a a) →+* S)
local notation "P" => AToricPeriodicBundle419.resolution x y a a hf hx ha
local notation "E" => ciso f
noncomputable def cells := baseShort f P
local notation "V" => cells x y a hf hx ha f

theorem outgoing :
    (V).g ≫ (E).hom = (E).hom ≫ entry (square (f (π x)) (f (π y)) (f (π a))) := by
  change (extS f).map ((P).complex.d 1 0) ≫ (E).hom = _
  have h : (P).complex.d 1 0 = matrix (-π a) (-π y) (π x) (π a) := by
    refine (ChainComplex.of_d (fun _ => F R) (AToricPeriodicBundle419.diff x y a a)
      (diff_square x y a a hf) 0).trans ?_
    change ld x y a a = _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change (-π a*p.1-π y*p.2, π x*p.1+π a*p.2) =
      (-π a*p.1+ -π y*p.2, π x*p.1+π a*p.2)
    rw [sub_eq_add_neg,neg_mul (π y)]
  rw [h]
  exact extend_signedOdd f (π x) (π y) (π a) (π a)

theorem incoming :
    (V).f ≫ (E).hom = (E).hom ≫ entry (squareAdj (f (π x)) (f (π y)) (f (π a))) := by
  change (extS f).map ((P).complex.d 2 1) ≫ (E).hom = _
  have h : (P).complex.d 2 1 = matrix (π a) (π y) (-π x) (-π a) := by
    refine (ChainComplex.of_d (fun _ => F R) (AToricPeriodicBundle419.diff x y a a)
      (diff_square x y a a hf) 1).trans ?_
    change ud x y a a = _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change (π a*p.1+π y*p.2, -π x*p.1-π a*p.2) =
      (π a*p.1+π y*p.2, -π x*p.1+ -π a*p.2)
    rw [sub_eq_add_neg,neg_mul (π a)]
  rw [h]
  exact extend_signedEven f (π x) (π y) (π a) (π a)

include hf hx ha in
theorem criterion (s : S) :
    torAction f s (ModuleCat.of R (I x y a a)) = 0 ↔
    EvenCycles419.Kills (square (f (π x)) (f (π y)) (f (π a)))
      (squareAdj (f (π x)) (f (π y)) (f (π a))) s :=
  measured f P _ _ s E E E (outgoing x y a hf hx ha f) (incoming x y a hf hx ha f)

#print axioms criterion
end EvenWire419
