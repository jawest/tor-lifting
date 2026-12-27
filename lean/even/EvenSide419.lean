import EvenPrecision419

namespace EvenSide419
open OddCentral419 OddJetOrders419 EvenMiddle419 EvenCut419 EvenCycles419
universe u
variable {k : Type u} [Field k] {N i v : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "S" => PowerSeries k
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N
open EvenOrder419 EvenPrecision419

/-- Only the order of the smallest outer coordinate is required. -/
theorem pivot {x y z : S} (hv : v≤N) (hx : T^v ∣ x) (hy : T^v ∣ y)
    (hz : T^v ∣ z^i) (U : Sˣ) (side : x=T^v*↑U ∨ y=T^v*↑U)
    (jet : T^N ∣ x*y-z^(2*i)) :
    ∃! e, Profile (π x) (π y) (π z) i v e := by
  have divide {p q : S} (h : p=T^v*↑U) (hq : T^v ∣ q) : p ∣ q := by
    rw [h,unit_dvd];exact hq
  have R (p r : S) (h : p=T^v*↑U) (eq : p*r=x*y-z^(2*i))
      (arc : T^N ∣ r → Formal (π x) (π y) (π z) i)
      (f : AlternatingIso (square (π x) (π y) ((π z)^i)) (squareAdj (π x) (π y) ((π z)^i))
        (diag (π p) (π r)) (diag (π r) (π p))) :
      ∃! e, Profile (π x) (π y) (π z) i v e := by
    obtain ⟨e,he,kill,horder⟩ := measure hv U h eq jet f
    have full : T^(N+v) ∣ x*y-z^(2*i) → Formal (π x) (π y) (π z) i :=
      fun d => arc (correct U h (eq.symm ▸ d))
    have sol := finish hv hx hy hz full he kill horder
    exact ⟨e,sol,fun _ g => profile_unique g sol⟩
  have pow : z^(2*i)=(z^i)^2 := by rw [mul_comm 2 i,pow_mul]
  rcases side with h|h
  · obtain ⟨u,hu⟩ := divide h hz
    obtain ⟨w,hw⟩ := divide h hy
    let r := x*(w-u*u)
    have eq : x*r=x*y-z^(2*i) := pow.symm ▸ middle_residual_x x y (z^i) u w hu hw
    apply R x r h eq
    · intro d
      refine ⟨x,y-r,z,rfl,(cut_eq _ _).mpr ?_,rfl,?_⟩
      · rw [show y-r-y= -r by ring];exact dvd_neg.mpr d
      linear_combination -eq
    · have hu' : (π z)^i=π x*π u := by rw [←map_pow,hu,map_mul]
      have hw' : π y=π x*π w := by rw [hw,map_mul]
      simpa only [r,map_mul,map_sub] using middle_even_diagonal (π x) (π y) ((π z)^i) (π u) (π w) hu' hw'
  obtain ⟨u,hu⟩ := divide h hz
  obtain ⟨w,hw⟩ := divide h hx
  let r := y*(w-u*u)
  have eq : y*r=x*y-z^(2*i) := pow.symm ▸ middle_residual_y x y (z^i) u w hu hw
  apply R y r h eq
  · intro d
    refine ⟨x-r,y,z,(cut_eq _ _).mpr ?_,rfl,rfl,?_⟩
    · rw [show x-r-x= -r by ring];exact dvd_neg.mpr d
    linear_combination -eq
  · have hu' : (π z)^i=π y*π u := by rw [←map_pow,hu,map_mul]
    have hw' : π x=π y*π w := by rw [hw,map_mul]
    simpa only [r,map_mul,map_sub] using middle_even_diagonal_y (π x) (π y) ((π z)^i) (π u) (π w) hu' hw'

#print axioms pivot
end EvenSide419

