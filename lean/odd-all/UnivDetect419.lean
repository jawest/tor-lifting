import UnivRead419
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

def reachesAt (i M : ℕ) (x y z : J) : Prop :=
  ∃ X Y Z : P, ρ X=x ∧ ρ Y=y ∧ ρ Z=z ∧ s₀^M ∣ X*Y-Z^(2*i+1)

variable (hi : 0 < i) (p : x*y=z^i*(z^1*z^i)) (ho : outer k N u x y)
    (hs : ∀ l, kills ((t k N)^l) (𝟙 (source k N i i 1 p)) ↔ L≤l)
    (hq : ∀ l, kills ((t k N)^l) (incl k N i i 1 p) ↔ Q≤l)
include hi p ho hs hq

theorem detector (X Y Z : P) (hx : ρ X=x) (hy : ρ Y=y) (hz : ρ Z=z)
    (s : ℕ) (su : s≤u) :
    s₀^(N+s) ∣ X*Y-Z^(2*i+1) ↔ Q+s≤2*L := by
  rw [show Z^(2*i+1)=Z*Z^i*Z^i by rw [pow_succ',two_mul,pow_add,mul_assoc]]
  refine read k N (u:=u) ?_ ?_ ?_ ?_ ?_ s su
  · rw [hx,hy];exact ho
  · rw [map_pow];exact dvd_pow_self _ hi.ne'
  · rw [hx,hy,hz,map_pow,hz];simpa only [pow_one] using p
  · intro l
    rw [hx,hy,hz,map_pow,hz]
    simpa only [pow_one] using (source_iff k N i i 1 p l).symm.trans (hs l)
  · intro l
    rw [hx,hy,map_pow,hz]
    simpa only [pow_one] using (image_iff k N i i 1 p l).symm.trans (hq l)

theorem at_window (s : ℕ) (su : s≤u) :
    reachesAt k N i (N+s) x y z ↔ Q+s≤2*L := by
  constructor
  · rintro ⟨X,Y,Z,hx,hy,hz,d⟩
    exact (detector k N hi p ho hs hq X Y Z hx hy hz s su).mp d
  · intro b
    exact ⟨R₀ x,R₀ y,R₀ z,rep_spec k N x,rep_spec k N y,rep_spec k N z,
      (detector k N hi p ho hs hq _ _ _ (rep_spec k N x) (rep_spec k N y)
        (rep_spec k N z) s su).mpr b⟩

theorem last_modulus (fail : 2*L<Q+u) (M : ℕ) :
    reachesAt k N i M x y z ↔ M≤N+2*L-Q := by
  have ql : Q≤L := by
    apply (hq _).mp
    apply (image_iff k N i i 1 p L).mpr
    exact image_le ((source_iff k N i i 1 p L).mp ((hs L).mpr le_rfl))
  have down {a b : ℕ} (hab : a≤b) : reachesAt k N i b x y z → reachesAt k N i a x y z := by
    rintro ⟨X,Y,Z,hx,hy,hz,d⟩
    exact ⟨X,Y,Z,hx,hy,hz,(pow_dvd_pow _ hab).trans d⟩
  constructor
  · intro liftM
    by_contra! high
    have := (at_window k N hi p ho hs hq (2*L-Q+1) (by omega)).mp (down (by omega) liftM)
    omega
  · intro low
    exact down (by omega : M≤N+(2*L-Q)) ((at_window k N hi p ho hs hq
      (2*L-Q) (by omega)).mpr (by omega))
end OddAll419
