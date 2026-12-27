import EvenCycles419
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

namespace EvenOrder419
open OddCentral419 OddJetOrders419 EvenMiddle419 EvenCut419 EvenCycles419
universe u
variable {k : Type u} [Field k] {N i v : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "S" => PowerSeries k
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N

/-- The actual odd-cycle test in the middle periodic model. -/
def middle (x y z : J) (i l : ℕ) : Prop :=
  Kills (square x y (z^i)) (squareAdj x y (z^i)) (τ^l)

theorem residual_order {p r : S} {β : ℕ} (hv : v≤N)
    (U : Sˣ) (C : Jˣ) (hp : p=T^v*↑U) (hr : π r=τ^β*↑C)
    (d : ℕ) (hd : d≤v) : T^(N+d) ∣ p*r ↔ N+d≤v+β := by
  have cut_d : N+d-v≤N := by omega
  rw [hp,show T^(N+d)=T^v*T^(N+d-v) by rw [←pow_add];congr 1;omega,mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ PowerSeries.X_ne_zero),U.isUnit.dvd_mul_left,
    ←cut_dvd cut_d,hr,C.isUnit.dvd_mul_right,pow_dvd_iff k N _ _ cut_d]
  omega

/-- Any compatible alternating reduction computes the same truncated determinant margin. -/
theorem measure {x y z p r : S} (hv : v≤N) (U : Sˣ) (hp : p=T^v*↑U)
    (he : p*r=x*y-z^(2*i)) (jet : T^N ∣ x*y-z^(2*i))
    (f : AlternatingIso (square (π x) (π y) ((π z)^i))
      (squareAdj (π x) (π y) ((π z)^i)) (diag (π p) (π r)) (diag (π r) (π p))) :
    ∃ e≤v, (∀ l, middle (π x) (π y) (π z) i l ↔ e≤l) ∧
      ∀ d≤v, T^(N+d) ∣ x*y-z^(2*i) ↔ d≤e := by
  obtain ⟨β,hβ,C,hr⟩ := AToricPlateauVal419.power_normal_form k N (π r)
  change π r=τ^β*↑C at hr
  have order := residual_order hv U C hp hr
  have low : N+0≤v+β := (order 0 (Nat.zero_le _)).mp (by rw [he,Nat.add_zero];exact jet)
  obtain ⟨u,hu⟩ := U.isUnit.map π
  refine ⟨v+β-N,by omega,?_,?_⟩
  · intro l
    rw [middle,transfer f,hp,map_mul,map_pow,cut_X,←hu,hr]
    exact diag_order hv hβ u C l
  intro d hd
  rw [←he,order d hd];omega

#print axioms residual_order
#print axioms measure
end EvenOrder419

