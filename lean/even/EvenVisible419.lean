import EvenSide419
import Mathlib.RingTheory.PowerSeries.Inverse

namespace EvenVisible419
open OddCentral419 OddJetOrders419 EvenMiddle419 EvenCut419 EvenCycles419
universe u
variable {k : Type u} [Field k] {N i v : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "S" => PowerSeries k
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N
open EvenOrder419 EvenPrecision419 EvenSide419

/-- Intrinsic visible order in the quotient; no representative or unit chosen. -/
def Visible (x : J) (a : ℕ) : Prop := τ^a ∣ x ∧ ¬τ^(a+1) ∣ x

theorem Visible.bound {x : J} (h : Visible x v) : v<N := by
  by_contra hn
  apply h.2
  have e := (zero_iff k N v).mpr (by omega)
  obtain ⟨a,ha⟩ := h.1
  rw [ha,e,zero_mul];exact dvd_zero _

theorem Visible.unique {x : J} {a b : ℕ} (h : Visible x a) (g : Visible x b) : a=b := by
  rcases lt_trichotomy a b with t|t|t
  · exact False.elim (h.2 ((pow_dvd_pow τ t).trans g.1))
  · exact t
  exact False.elim (g.2 ((pow_dvd_pow τ t).trans h.1))

theorem visible_unit {x : J} (h : v<N) (U : Jˣ) (hx : x=τ^v*↑U) : Visible x v := by
  subst x
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [U.isUnit.dvd_mul_right,pow_dvd_iff k N _ _ h]
  omega

theorem Visible.rep {x : J} (h : Visible x v) {f : S} (hf : π f=x) :
    ∃ u : Sˣ, f=T^v*↑u := by
  obtain ⟨a,ha⟩ := (cut_dvd h.bound.le f).mp (hf.symm ▸ h.1)
  have u : IsUnit a := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    intro c
    obtain ⟨y,hy⟩ := PowerSeries.X_dvd_iff.mpr c
    apply h.2
    rw [←hf,cut_dvd h.bound,ha,hy,pow_succ,←mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨U,e⟩ := u
  exact ⟨U,by rw [e,ha]⟩

theorem representative (x : J) : ∃ f : S, π f=x := by
  obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨q,(cut_poly q).trans hq⟩

/-- The actual pivot hypothesis is that a least outer coordinate is visible
and divides the middle power. This includes either orientation and a tie. -/
theorem criterion {x y z : J} (hx : τ^v ∣ x) (hy : τ^v ∣ y) (hz : τ^v ∣ z^i)
    (hm : Visible x v ∨ Visible y v) (jet : x*y=z^(2*i)) :
    ∃! e, Profile x y z i v e := by
  have hv : v≤N := (hm.elim Visible.bound Visible.bound).le
  obtain ⟨f,rfl⟩ := representative x
  obtain ⟨g,rfl⟩ := representative y
  obtain ⟨h,rfl⟩ := representative z
  have cond : T^N ∣ f*g-h^(2*i) := by
    apply (cut_eq _ _).mp
    rw [map_mul,map_pow,jet]
  have side : ∃ U : Sˣ, f=T^v*↑U ∨ g=T^v*↑U := by
    rcases hm with a|a
    · obtain ⟨u,hu⟩ := a.rep (f:=f) rfl
      exact ⟨u,Or.inl hu⟩
    obtain ⟨u,hu⟩ := a.rep (f:=g) rfl
    exact ⟨u,Or.inr hu⟩
  obtain ⟨U,hU⟩ := side
  rw [←map_pow] at hz
  exact pivot hv ((cut_dvd hv _).mp hx) ((cut_dvd hv _).mp hy)
    ((cut_dvd hv _).mp hz) U hU cond

theorem balanced {x y z : J} {a b q : ℕ} (_hi : 0 < i)
    (hx : Visible x a) (hy : Visible y b) (hz : Visible z q)
    (bal : a+b=2*i*q) (jet : x*y=z^(2*i)) :
    ∃! e, Profile x y z i (min a b) e := by
  have hm : min a b ≤ q*i := by rw [mul_assoc,mul_comm i q] at bal;omega
  have hpow : τ^(q*i) ∣ z^i := by rw [pow_mul];exact pow_dvd_pow_of_dvd hz.1 i
  apply criterion ((pow_dvd_pow τ (min_le_left _ _)).trans hx.1)
    ((pow_dvd_pow τ (min_le_right _ _)).trans hy.1) ((pow_dvd_pow τ hm).trans hpow) _ jet
  rcases le_total a b with e|e
  · rw [min_eq_left e];exact Or.inl hx
  rw [min_eq_right e];exact Or.inr hy

#print axioms Visible.rep
#print axioms criterion
#print axioms balanced
end EvenVisible419

