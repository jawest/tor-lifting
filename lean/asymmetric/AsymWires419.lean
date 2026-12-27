import AsymCore419
import AToricAdjacentTor419
import AToricHomologyTest419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419

set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

open AToricHomologyTest419 AToricAdjacentTor419 AToricFixed419 AToricPeriodicExact419
variable [IsDomain R] {B : Type} [CommRing B] (x y a b c : R)
local notation "g" => rel x y a (c*b)
local notation "π" => fixedMk g
variable (f : Q (rel x y a (c*b)) →+* B)
abbrev sc := ModuleCat.extendScalars.{0,0,0} f
abbrev co := (sc x y a b c f).mapHomologicalComplex (ComplexShape.down ℕ)
abbrev torInc := ((sc x y a b c f).leftDerived 1).map (idealInc x y a b c)
abbrev torS := ((sc x y a b c f).leftDerived 1).obj (ModuleCat.of (Q g) (FI g x (c*a)))
abbrev torT := ((sc x y a b c f).leftDerived 1).obj (ModuleCat.of (Q g) (FI g x a))
abbrev sh (D : Type) [CommRing D] := HomologicalComplex.shortComplexFunctor'
  (ModuleCat D) (ComplexShape.down ℕ) 2 1 0
def via (D : Type) [CommRing D] : (HomologicalComplex.homologyFunctor
    (ModuleCat D) (ComplexShape.down ℕ) 1) ≅ sh D ⋙ ShortComplex.homologyFunctor (ModuleCat D) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq'; rfl) (by simp)

variable (hg : rel x y a (c*b)≠0) (hx : Prime x) (ha : ¬x ∣ a) (hc : ¬x ∣ c*a)
local notation "P" => srcRes x y a b c hg hx hc
local notation "T" => tgtRes x y a b c hg hx ha
local notation "G" => sc x y a b c f
local notation "GG" => co x y a b c f
local notation "E" => ciso f
local notation "L" => liftInc x y a b c hg hx ha hc
abbrev src := (sh B).obj ((GG).obj (P).complex)
abbrev tgt := (sh B).obj ((GG).obj (T).complex)
abbrev lift : src x y a b c f hg hx hc ⟶ tgt x y a b c f hg hx ha :=
  (sh B).map ((GG).map L)

theorem wireS0 : (src x y a b c f hg hx hc).g ≫ (E).hom =
    (E).hom ≫ dif (f (π x)) (f (π y)) (f (π c)*f (π a)) (f (π b)) 0 := by
  change (G).map ((P).complex.d 1 0) ≫ (E).hom = _
  have he : (P).complex.d 1 0 = dif (π x) (π y) (π (c*a)) (π b) 0 :=
    ChainComplex.of_d (fun _ => F (Q g)) (dif (π x) (π y) (π (c*a)) (π b))
      (dif_square _ _ _ _ (fact g x y (c*a) b (rel_eq x y a b c))) 0
  rw [he]
  simp only [dif, Nat.reduceMod, if_true,extend_signedOdd,map_mul]

theorem wireS1 : (src x y a b c f hg hx hc).f ≫ (E).hom =
    (E).hom ≫ dif (f (π x)) (f (π y)) (f (π c)*f (π a)) (f (π b)) 1 := by
  change (G).map ((P).complex.d 2 1) ≫ (E).hom = _
  have he : (P).complex.d 2 1 = dif (π x) (π y) (π (c*a)) (π b) 1 :=
    ChainComplex.of_d (fun _ => F (Q g)) (dif (π x) (π y) (π (c*a)) (π b))
      (dif_square _ _ _ _ (fact g x y (c*a) b (rel_eq x y a b c))) 1
  rw [he]
  simp only [dif, Nat.reduceMod, one_ne_zero,if_false,extend_signedEven,map_mul]

theorem wireT0 : (tgt x y a b c f hg hx ha).g ≫ (E).hom =
    (E).hom ≫ dif (f (π x)) (f (π y)) (f (π a)) (f (π c)*f (π b)) 0 := by
  change (G).map ((T).complex.d 1 0) ≫ (E).hom = _
  have he : (T).complex.d 1 0 = dif (π x) (π y) (π a) (π (c*b)) 0 :=
    ChainComplex.of_d (fun _ => F (Q g)) (dif (π x) (π y) (π a) (π (c*b)))
      (dif_square _ _ _ _ (fact g x y a (c*b) rfl)) 0
  rw [he]
  simp only [dif, Nat.reduceMod, if_true,extend_signedOdd,map_mul]

theorem wireT1 : (tgt x y a b c f hg hx ha).f ≫ (E).hom =
    (E).hom ≫ dif (f (π x)) (f (π y)) (f (π a)) (f (π c)*f (π b)) 1 := by
  change (G).map ((T).complex.d 2 1) ≫ (E).hom = _
  have he : (T).complex.d 2 1 = dif (π x) (π y) (π a) (π (c*b)) 1 :=
    ChainComplex.of_d (fun _ => F (Q g)) (dif (π x) (π y) (π a) (π (c*b)))
      (dif_square _ _ _ _ (fact g x y a (c*b) rfl)) 1
  rw [he]
  simp only [dif, Nat.reduceMod, one_ne_zero,if_false,extend_signedEven,map_mul]

end Asym419
