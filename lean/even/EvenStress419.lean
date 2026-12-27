import EvenComplete419

namespace EvenStress419
open OddJetOrders419 EvenMiddle419 EvenCut419 EvenOrder419 EvenPrecision419
open EvenVisible419 EvenCapped419 EvenTor419 EvenComplete419
universe u
variable (k : Type u) [Field k]
local notation "τ" => t k 7
local notation "J" => B k 7
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "π" => cut k 7

theorem order {a : ℕ} (h : a<7) : ord (τ^a)=a := by
  apply le_antisymm
  · exact (pow_dvd_iff k 7 _ _ (ord_spec (τ^a)).1).mp
      ((ord_dvd _ (ord_spec (τ^a)).1).mpr le_rfl)
  exact (ord_dvd _ h.le).mp (dvd_refl _)

def InnerTest : Prop :=
  ∃ j : τ^5*τ^5=(τ^2)^(2*2), Measure j 4 1 ∧
    ¬Vanishes _ _ _ j 0 ∧ Vanishes _ _ _ j 1 ∧
    Lifts (τ^5) (τ^5) (τ^2) 2 8 ∧ ¬Lifts (τ^5) (τ^5) (τ^2) 2 9 ∧
    ¬Formal (τ^5) (τ^5) (τ^2) 2

theorem inner_test : InnerTest k := by
  have j : τ^5*τ^5=(τ^2)^(2*2) := by
    rw [←pow_add,←pow_mul,(zero_iff k 7 _).mpr (by decide),(zero_iff k 7 _).mpr (by decide)]
  have h := order k (by decide : 5<7)
  obtain ⟨l,_,p,no,at_m⟩ := inner_only (v:=4) j
    (by rw [order k (by decide : 2<7)]) (by omega) (by omega)
  have m (n) : Vanishes _ _ _ j n ↔ 1≤n := (native_iff j n).trans (p.2.1 n)
  refine ⟨j,⟨l ▸ cap _ _ _ _,m⟩,mt (m 0).mp (by decide),(m 1).mpr le_rfl,
    (at_m _).mpr le_rfl,mt (at_m _).mp (by decide),no⟩

theorem hidden_test :
    ∃ j : (0:J)*0=(τ^4)^(2*2), Measure j 7 7 ∧
      Formal 0 0 (τ^4) 2 ∧ ¬Vanishes _ _ _ j 6 ∧ Vanishes _ _ _ j 7 ∧
      ∀ v e, ¬Reading j v e := by
  have w : (τ^4)^2=0 := by rw [←pow_mul]; exact (zero_iff k 7 _).mpr (by decide)
  have j : (0:J)*0=(τ^4)^(2*2) := by rw [pow_mul,w];simp
  obtain ⟨m,h,f⟩ := zero_edge w j
  exact ⟨j,m,h,mt (m.2 _).mp (by decide),(m.2 _).mpr le_rfl,f⟩

/-- In the unbalanced outer case e can be zero while the first lift already fails. -/
theorem outer_test :
    ∃ j : τ^3*τ^4=(τ^2)^(2*2), Measure j 3 0 ∧
      Vanishes _ _ _ j 0 ∧ ¬Lifts (τ^3) (τ^4) (τ^2) 2 8 := by
  have j : τ^3*τ^4=(τ^2)^(2*2) := by
    rw [←pow_add,←pow_mul,(zero_iff k 7 _).mpr (by decide),(zero_iff k 7 _).mpr (by decide)]
  have l : least (τ^3) (τ^4) (τ^2) 2=3 := by
    rw [least,order k (by decide : 3<7),order k (by decide : 4<7),order k (by decide : 2<7)]
    rfl
  obtain ⟨a,m,p⟩ := EvenComplete419.detect j
  rw [l] at m p
  have r := p.2.2.2.2 (T^3) (T^4) (T^2) (by rw [map_pow,cut_X])
    (by rw [map_pow,cut_X]) (by rw [map_pow,cut_X]) 1 (by decide)
  have h : ¬1≤a := by
    intro ha
    have z := r.mpr ha
    have dv : T^8 ∣ T^7 := by
      rw [←pow_add,←pow_mul] at z
      exact (dvd_sub_left (dvd_refl (T^8))).mp z
    rw [show (8:ℕ)=7+1 by rfl,pow_succ] at dv
    have q : T ∣ (1 : PowerSeries k) :=
      (mul_dvd_mul_iff_left (pow_ne_zero 7 PowerSeries.X_ne_zero)).mp (by rw [mul_one];exact dv)
    simp [PowerSeries.X_dvd_iff] at q
  have a0 : a=0 := by omega
  subst a
  exact ⟨j,m,(m.2 _).mpr le_rfl,mt (p.2.2.2.1 _).mp (by decide)⟩

theorem fields :
    InnerTest (ZMod 2) ∧ InnerTest (ZMod 3) :=
  ⟨inner_test _,inner_test _⟩

local notation "δ" => t (ZMod 3) 7

/-- The second pivot is t⁶−t⁴, not its opposite. -/
theorem sign :
    δ^4*(δ*δ-1)=δ^6-δ^4 ∧ δ^4*(δ*δ-1)≠δ^4-δ^6 := by
  refine ⟨by ring,?_⟩
  intro h
  have bad : (2 : B (ZMod 3) 7)*δ^4 = 0 := by
    have z : δ^8=0 := (zero_iff _ _ _).mpr (by decide)
    linear_combination -(1+δ^2)*h + 2*z
  have nz : δ^4≠0 := mt (zero_iff _ _ _).mp (by decide)
  have e : (2 : B (ZMod 3) 7)*2=1 := by
    have f := (mk (ZMod 3) 7).comp (Polynomial.C : ZMod 3 →+* Polynomial (ZMod 3))
    simpa only [map_mul,map_one,map_ofNat] using congrArg f (by decide : (2:ZMod 3)*2=1)
  apply nz
  rw [←one_mul (δ^4),←e,mul_assoc,bad,mul_zero]

/-- A signed identification of the actual pair for the F₃ sample. -/
noncomputable def signed_pair :
    OddCentral419.AlternatingIso (square (δ^5) (δ^5) ((δ^2)^2))
      (squareAdj (δ^5) (δ^5) ((δ^2)^2))
      (OddCentral419.diag (δ^4) (δ^6-δ^4)) (OddCentral419.diag (δ^6-δ^4) (δ^4)) := by
  have f := EvenInner419.inner (δ^4) δ δ
  rw [sign.1,←pow_succ] at f
  rw [←pow_mul]
  exact f

#print axioms signed_pair
#print axioms fields
#print axioms sign
#print axioms hidden_test
#print axioms outer_test
end EvenStress419
