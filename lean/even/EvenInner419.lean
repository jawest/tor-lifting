import EvenRead419

namespace EvenInner419
open OddCentral419 OddJetOrders419 EvenMiddle419 EvenCut419 EvenCycles419
open EvenOrder419 EvenPrecision419 EvenSide419 EvenVisible419 EvenRead419
universe u
variable {k : Type u} [Field k] {N i v : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "S" => PowerSeries k
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N

open OddDiagram419
section
variable {R : Type u} [CommRing R]

/-- Pivot at the middle power. The signs make the reduced product xy−w². -/
def rotate (w u b : R) :
    AlternatingIso (square (w*u) (w*b) w) (squareAdj (w*u) (w*b) w)
      (positive w (-u) b (-1)) (positiveAdj w (-u) b (-1)) where
  even := -1
  evenInv := -1
  odd := 1
  oddInv := 1
  even_l := by simp
  even_r := by simp
  odd_l := by simp
  odd_r := by simp
  comp1 := by pmcalc
  comp2 := by pmcalc

def inner (w u b : R) :
    AlternatingIso (square (w*u) (w*b) w) (squareAdj (w*u) (w*b) w)
      (diag w (w*(u*b-1))) (diag (w*(u*b-1)) w) := by
  have r := trans (rotate w u b) (positive_diagonal w (-u) b (-1))
  rwa [show (-1:R)- -u*b=u*b-1 by ring] at r
end

theorem strictRep {x y z : S} (hv : v<N) (U : Sˣ)
    (hw : z^i=T^v*↑U) (hx : T^(v+1) ∣ x) (hy : T^(v+1) ∣ y)
    (jet : T^N ∣ x*y-z^(2*i)) :
    N≤v+v ∧ Profile (π x) (π y) (π z) i v (v+v-N) := by
  have div {p : S} (h : T^(v+1) ∣ p) : ∃ a, p=z^i*a ∧ T ∣ a := by
    have e : z^i*T ∣ p := by
      rw [hw,mul_right_comm,unit_dvd,←pow_succ]; exact h
    obtain ⟨c,hc⟩ := e
    exact ⟨T*c,by rw [hc,mul_assoc],dvd_mul_right _ _⟩
  obtain ⟨u,ux,ut⟩ := div hx
  obtain ⟨b,by',_⟩ := div hy
  have unit : IsUnit (u*b-1) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_sub,map_mul,(PowerSeries.X_dvd_iff.mp ut),zero_mul,map_one,zero_sub]
    exact isUnit_one.neg
  obtain ⟨V,hV⟩ := U.isUnit.mul unit
  let r := z^i*(u*b-1)
  have hr : r=T^v*↑V := by rw [hV,←mul_assoc,←hw]
  have eq : z^i*r=x*y-z^(2*i) := by
    rw [ux,by',mul_comm 2 i,pow_mul]
    dsimp only [r];ring
  obtain ⟨u',hu⟩ := U.isUnit.map π
  obtain ⟨v',hb⟩ := V.isUnit.map π
  have eu : π (z^i)=τ^v*↑u' := by rw [hw,map_mul,map_pow,cut_X,hu]
  have ev : π r=τ^v*↑v' := by rw [hr,map_mul,map_pow,cut_X,hb]
  have o (d) (hd : d≤v) : T^(N+d) ∣ x*y-z^(2*i) ↔ N+d≤v+v := by
    rw [←eq];exact residual_order hv.le U v' hw ev d hd
  have lo : N≤v+v := (o 0 (Nat.zero_le _)).mp jet
  have kill (l : ℕ) : middle (π x) (π y) (π z) i l ↔ v+v-N≤l := by
    have h := inner (π (z^i)) (π u) (π b)
    rw [show π (z^i)*(π u*π b-1)=π r by simp only [r,map_mul,map_sub,map_one]] at h
    rw [middle,ux,by',map_mul,map_mul,←map_pow,transfer h,eu,ev]
    exact diag_order hv.le hv.le u' v' l
  have hlt : v+v-N<v := by omega
  refine ⟨lo,finish hv.le ((pow_dvd_pow T (Nat.le_succ v)).trans hx)
    ((pow_dvd_pow T (Nat.le_succ v)).trans hy) ⟨↑U,hw⟩ ?_ hlt.le kill ?_⟩
  · intro e; have := (o v le_rfl).mp e;omega
  intro d hd
  rw [o d hd];omega

#print axioms inner
#print axioms strictRep
end EvenInner419
