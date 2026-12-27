import UnivAll419
noncomputable section
namespace OddAll419
open Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 800000
variable {R : Type} [CommRing R]


variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

local notation "P" => Polynomial k
local notation "s₀" => (Polynomial.X : Polynomial k)
local notation "ρ" => jetMk k N


open AToricHomologyTest419
variable {u L Q i : ℕ} {x y z : AToricJetSpecialize419.D k N}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "R₀" => rep k N

theorem different {a b : P} (h : ℕ) (da : s₀^h ∣ a) (db : s₀^h ∣ b)
    (diff : ¬(s₀^(h+1) ∣ a ↔ s₀^(h+1) ∣ b)) :
    s₀^h ∣ a-b ∧ ¬s₀^(h+1) ∣ a-b := by
  refine ⟨dvd_sub da db,fun e => diff ⟨fun ha => ?_,fun hb => ?_⟩⟩
  · exact (dvd_sub_right ha).mp e
  · exact (dvd_sub_left hb).mp e

variable (hi : 0 < i) (p : x*y=z^i*(z^1*z^i)) (ho : outer k N u x y)
    (hs : ∀ l, kills ((t k N)^l) (𝟙 (source k N i i 1 p)) ↔ L≤l)
    (hq : ∀ l, kills ((t k N)^l) (incl k N i i 1 p) ↔ Q≤l)
include hi p ho hs hq

theorem mismatch (X Y Z : P) (hx : ρ X=x) (hy : ρ Y=y) (hz : ρ Z=z)
    (h : ℕ) (hn : N≤h) (hu : h<N+u)
    (dp : s₀^h ∣ X*Y) (dz : s₀^h ∣ Z^(2*i+1))
    (diff : ¬(s₀^(h+1) ∣ X*Y ↔ s₀^(h+1) ∣ Z^(2*i+1))) :
    ¬arc k N i x y z ∧ h=N+2*L-Q ∧ (∀ M, reachesAt k N i M x y z ↔ M≤h) := by
  obtain ⟨a,b⟩ := different k h dp dz diff
  have test := detector k N hi p ho hs hq X Y Z hx hy hz
  have lo := test (h-N) (by omega)
  have up := test (h+1-N) (by omega)
  rw [Nat.add_sub_of_le hn] at lo
  rw [Nat.add_sub_of_le (by omega : N≤h+1)] at up
  have l := lo.mp a
  have h' := mt up.mpr b
  have e : h=N+2*L-Q := by omega
  rw [arc_iff k N hi p ho hs hq]
  exact ⟨by omega,e,fun M => by rw [e];exact last_modulus k N hi p ho hs hq (by omega) M⟩

theorem invisible_products (X Y Z : P) (hx : ρ X=x) (hy : ρ Y=y) (hz : ρ Z=z)
    (dp : s₀^(N+u) ∣ X*Y) (dz : s₀^(N+u) ∣ Z^(2*i+1)) :
    arc k N i x y z := (arc_iff k N hi p ho hs hq).mpr
      ((detector k N hi p ho hs hq X Y Z hx hy hz u le_rfl).mp (dvd_sub dp dz))
end OddAll419
