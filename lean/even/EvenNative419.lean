import EvenJet419
import EvenWire419

namespace EvenTor419
open AToricPeriodicExact419 EvenBase419 OddJetOrders419
open EvenMiddle419 EvenOrder419 EvenPrecision419 EvenRead419 EvenVisible419 EvenCut419
open OddCentral419 CategoryTheory CategoryTheory.Limits
universe u

/-- Replacing the ideal by an isomorphic module conjugates the Tor endomorphism. -/
theorem ideal_iso {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (s : S)
    {X Y : ModuleCat.{u} R} (p : X ≅ Y) :
    torAction f s X = 0 ↔ torAction f s Y = 0 := by
  let T := (CategoryTheory.Tor (ModuleCat.{u} R) 1).obj (coeffObj f)
  have h : T.map p.hom ≫ torAction f s Y = torAction f s X ≫ T.map p.hom :=
    ((CategoryTheory.Tor (ModuleCat.{u} R) 1).map (coeffMap f s)).naturality p.hom
  constructor
  · intro g
    apply (cancel_epi (T.map p.hom)).mp
    rw [h,g,zero_comp,comp_zero]
  intro g
  apply (cancel_mono (T.map p.hom)).mp
  rw [←h,g,zero_comp,comp_zero]

variable {k : Type u} [Field k] {N i v e : ℕ}
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N
local notation "T" => (PowerSeries.X : PowerSeries k)
variable {x y z : B k N} (jet : x*y=z^(2*i))

/-- The periodic calculation measures an actual endomorphism of Tor, even before
visibility and balance are imposed. -/
theorem native_iff (l : ℕ) : Vanishes x y z jet l ↔ middle x y z i l := by
  have h := EvenWire419.criterion (Xc k) (Yc k) (Zc k ^ i) (cone_hyp k i i).1
    (cone_hyp k i i).2.1 (cone_hyp k i i).2.2 (jetMap x y z jet) (τ^l)
  rw [map_pow,map_pow,coeffX,coeffY,coeffZ] at h
  exact h

def Reading (v e : ℕ) : Prop :=
  (∀ n, Content (square x y (z^i)) (τ^n) ↔ n≤v) ∧
  (∀ n, Vanishes x y z jet n ↔ e≤n)

theorem reading_iff :
    Reading jet v e ↔ Data (square x y (z^i)) (squareAdj x y (z^i)) v e := by
  simp only [Reading,native_iff,middle,Data]

theorem reading_iso {x' y' z' : J} (jet' : x'*y'=z'^(2*i))
    (p : AlternatingIso (square x y (z^i)) (squareAdj x y (z^i))
      (square x' y' (z'^i)) (squareAdj x' y' (z'^i))) :
    Reading jet v e ↔ Reading jet' v e :=
  (reading_iff jet).trans ((data_iso p).trans (reading_iff jet').symm)

variable {a b q : ℕ}

theorem detect (hi : 0 < i) (hx : Visible x a) (hy : Visible y b) (hz : Visible z q)
    (bal : a+b=2*i*q) :
    ∃ e, Reading jet (min a b) e ∧ Profile x y z i (min a b) e := by
  obtain ⟨d,h,p⟩ := EvenRead419.read hi hx hy hz bal jet
  exact ⟨d,(reading_iff jet).mpr h,p⟩

theorem recover (hi : 0 < i) (hx : Visible x a) (hy : Visible y b) (hz : Visible z q)
    (bal : a+b=2*i*q) (m : Reading jet v e) :
    v=min a b ∧ e≤v ∧ (Formal x y z i ↔ e=v) ∧
    (∀ n, Lifts x y z i n ↔ e=v ∨ n≤N+e) ∧
    ∀ f g h : PowerSeries k, π f=x → π g=y → π h=z →
      ∀ d≤v, T^(N+d) ∣ f*g-h^(2*i) ↔ d≤e := by
  obtain ⟨d,h,p⟩ := detect jet hi hx hy hz bal
  obtain ⟨rfl,rfl⟩ := read_unique ((reading_iff jet).mp m) ((reading_iff jet).mp h)
  exact ⟨rfl,p.1,p.2.2⟩

#print axioms ideal_iso
#print axioms native_iff
#print axioms reading_iso
#print axioms detect
#print axioms recover
end EvenTor419
