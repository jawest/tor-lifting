import EvenNative419

namespace EvenTor419
open EvenOrder419 EvenVisible419 EvenCut419 EvenPrecision419 OddJetOrders419
open CategoryTheory EvenSample419
universe u
variable {k : Type u} [Field k] {N i a b q : ℕ}
variable {x y z : B k N} (jet : x*y=z^(2*i))

/-- A single native Tor endomorphism suffices at any requested precision.
The disjunction handles the unit-pivot and zero-step cases. -/
theorem test (hi : 0 < i) (hx : Visible x a) (hy : Visible y b) (hz : Visible z q)
    (bal : a+b=2*i*q) :
    (Formal x y z i ↔ min a b=0 ∨ ¬Vanishes x y z jet (min a b-1)) ∧
    ∀ d, Lifts x y z i (N+d) ↔ min d (min a b)=0 ∨
      ¬Vanishes x y z jet (min d (min a b)-1) := by
  obtain ⟨e,h,p⟩ := detect jet hi hx hy hz bal
  have hev := p.1
  constructor
  · rw [p.2.2.1,h.2]
    omega
  intro d
  rw [p.2.2.2.1,h.2]
  omega

section Samples
variable (K : Type u) [Field K]
local notation "π" => cut K 7
local notation "T" => (PowerSeries.X : PowerSeries K)

/-- Two jets of the same visible orders with different Tor action. -/
def Check (a b : ℕ) : Prop :=
  let x := π (A K a)
  let y := π (Bbad K b)
  let y' := π (Bgood K b)
  let z := π (Z K)
  ∃ (j : x*y=z^(2*2)) (j' : x*y'=z^(2*2)),
    Vanishes x y z j 2 ∧ ¬Vanishes x y z j 1 ∧
    Lifts x y z 2 9 ∧ ¬Lifts x y z 2 10 ∧ ¬Formal x y z 2 ∧
    Formal x y' z 2 ∧ ¬Vanishes x y' z j' 2 ∧ Vanishes x y' z j' (min a b)

theorem check (a b : ℕ) (ha : 3≤a) (hb : 3≤b) (bal : a+b=8) : Check K a b := by
  obtain ⟨g,f⟩ := residual K bal
  have j : π (A K a)*π (Bbad K b)=π (Z K)^(2*2) := by
    rw [←map_pow,←map_mul,cut_eq,show 2*2=4 by rfl,f]
    exact dvd_mul_of_dvd_left (pow_dvd_pow T (by decide : 7≤9)) _
  have j' : π (A K a)*π (Bgood K b)=π (Z K)^(2*2) := by
    rw [←map_pow,←map_mul,g]
  have p := EvenSample419.control K a b ha hb bal
  have s := (EvenSample419.strict K a b ha hb bal).2
  refine ⟨j,j',?_,?_,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,?_,?_⟩
  · exact (native_iff j _).mpr p.1
  · exact mt (native_iff j _).mp p.2.1
  · exact mt (native_iff j' _).mp p.2.2.2.2.2.2
  exact (native_iff j' _).mpr ((s.2.1 _).mpr le_rfl)

theorem pivots : Check K 3 5 ∧ Check K 5 3 ∧ Check K 4 4 :=
  ⟨check K _ _ (by decide) (by decide) rfl,check K _ _ (by decide) (by decide) rfl,
    check K _ _ (by decide) (by decide) rfl⟩

theorem char_two : Check (ZMod 2) 3 5 ∧ Check (ZMod 2) 5 3 ∧ Check (ZMod 2) 4 4 :=
  pivots (ZMod 2)

theorem char_three : Check (ZMod 3) 3 5 ∧ Check (ZMod 3) 5 3 ∧ Check (ZMod 3) 4 4 :=
  pivots (ZMod 3)
end Samples

#print axioms test
#print axioms char_two
#print axioms char_three
end EvenTor419
