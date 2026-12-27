import AToricJetSpecialize419
import EvenMatrix419
import AToricPeriodicBundle419

namespace EvenTor419
open AToricPeriodicExact419 EvenBase419 OddJetOrders419
open CategoryTheory
universe u
variable {k : Type u} [Field k] {N i : ℕ}
local notation "J" => OddJetOrders419.B k N
local notation "R" => AToricPeriodicExact419.Cone k i i
local notation "X₀" => Xc k
local notation "Y₀" => Yc k
local notation "Z₀" => Zc k
local notation "A₀" => Z₀ ^ i
abbrev proj {A : Type u} [CommRing A] (g : A) : A →+* AToricPeriodicExact419.Q g :=
  Ideal.Quotient.mk _
local notation "π" => proj (AToricPeriodicExact419.rel X₀ Y₀ A₀ A₀)
local notation "c" => RingHom.comp (mk k N) Polynomial.C

noncomputable def jetMap (x y z : J) (jet : x*y=z^(2*i)) : R →+* J :=
  EvenPublic419.descend X₀ Y₀ Z₀ i (AToricJetSpecialize419.eval3 k c x y z) (by
    change AToricJetSpecialize419.eval3 k c x y z (AToricJetSpecialize419.Xc k) *
      AToricJetSpecialize419.eval3 k c x y z (AToricJetSpecialize419.Yc k) =
      AToricJetSpecialize419.eval3 k c x y z (AToricJetSpecialize419.Zc k) ^ (2*i)
    simp only [AToricJetSpecialize419.eval3_x,AToricJetSpecialize419.eval3_y,
      AToricJetSpecialize419.eval3_z]
    exact jet)

theorem coeffX (x y z : J) (jet : x*y=z^(2*i)) : jetMap x y z jet (π X₀) = x := by exact AToricJetSpecialize419.eval3_x k c x y z
theorem coeffY (x y z : J) (jet : x*y=z^(2*i)) : jetMap x y z jet (π Y₀) = y := by exact AToricJetSpecialize419.eval3_y k c x y z
theorem coeffZ (x y z : J) (jet : x*y=z^(2*i)) : jetMap x y z jet (π Z₀) = z := by exact AToricJetSpecialize419.eval3_z k c x y z

noncomputable abbrev midIdeal (k : Type u) [Field k] (i : ℕ) :=
  ModuleCat.of (Cone k i i) (AToricPeriodicBundle419.I (Xc k) (Yc k) (Zc k ^ i) (Zc k ^ i))

/-- Vanishing in the native bifunctor, with the jet coefficient in slot one. -/
def Vanishes (x y z : J) (jet : x*y=z^(2*i)) (l : ℕ) : Prop :=
  torAction (jetMap x y z jet) (t k N ^ l) (midIdeal k i) = 0

#print axioms coeffX
#print axioms Vanishes
end EvenTor419
