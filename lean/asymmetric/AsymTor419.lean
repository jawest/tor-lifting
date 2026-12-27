import AsymWires419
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

variable (hg : rel x y a (c*b)≠0) (hx : Prime x) (ha : ¬x ∣ a) (hc : ¬x ∣ c*a)
local notation "P" => srcRes x y a b c hg hx hc
local notation "T" => tgtRes x y a b c hg hx ha
local notation "G" => sc x y a b c f
local notation "GG" => co x y a b c f
local notation "E" => ciso f
local notation "L" => liftInc x y a b c hg hx ha hc

local notation "S₁" => src x y a b c f hg hx hc
local notation "T₁" => tgt x y a b c f hg hx ha
local notation "M" => lift x y a b c f hg hx ha hc
local notation "u" => f (π x)
local notation "v" => f (π y)
local notation "A" => f (π a)
local notation "B₀" => f (π b)
local notation "C" => f (π c)

include hg hx ha hc in
theorem actual_image (l : B) :
    kills l (torInc x y a b c f) ↔ ArrKill u v A B₀ C l := by
  have e := kills_congr ((P).isoLeftDerivedObj G 1) ((T).isoLeftDerivedObj G 1) l
    (torInc x y a b c f) ((GG ⋙ HomologicalComplex.homologyFunctor _ _ 1).map L)
    (actual_derived_comm x y a b c f hg hx ha hc 1)
  have e' := kills_congr ((via B).app ((GG).obj (P).complex))
    ((via B).app ((GG).obj (T).complex)) l _ (ShortComplex.homologyMap M)
    ((via B).hom.naturality ((GG).map L))
  exact e.trans (e'.trans (kills_coordinates M l E E E E
    (dif u v (C*A) B₀ 0) (dif u v A (C*B₀) 1) (dg C 1)
    (wireS0 x y a b c f hg hx hc) (wireT1 x y a b c f hg hx ha)
    (actual_derived_entries x y a b c f hg hx ha hc 1)))

include hg hx hc in
theorem actual_S (l : B) :
    kills l (𝟙 (torS x y a b c f)) ↔ EndKill u v (C*A) B₀ l := by
  let i : torS x y a b c f ≅ (S₁).homology :=
    (P).isoLeftDerivedObj G 1 ≪≫ (via B).app ((GG).obj (P).complex)
  have e := kills_congr i i l (𝟙 _) (ShortComplex.homologyMap (𝟙 S₁)) (by simp)
  exact e.trans (kills_coordinates (𝟙 S₁) l E E E E
    (dif u v (C*A) B₀ 0) (dif u v (C*A) B₀ 1) (𝟙 _)
    (wireS0 x y a b c f hg hx hc) (wireS1 x y a b c f hg hx hc) (by simp))

include hg hx ha in
theorem actual_T (l : B) :
    kills l (𝟙 (torT x y a b c f)) ↔ EndKill u v A (C*B₀) l := by
  let i : torT x y a b c f ≅ (T₁).homology :=
    (T).isoLeftDerivedObj G 1 ≪≫ (via B).app ((GG).obj (T).complex)
  have e := kills_congr i i l (𝟙 _) (ShortComplex.homologyMap (𝟙 T₁)) (by simp)
  exact e.trans (kills_coordinates (𝟙 T₁) l E E E E
    (dif u v A (C*B₀) 0) (dif u v A (C*B₀) 1) (𝟙 _)
    (wireT0 x y a b c f hg hx ha) (wireT1 x y a b c f hg hx ha) (by simp))

end Asym419
