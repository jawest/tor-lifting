import UnivExtend419
import AsymJet419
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

variable {x y A C : Polynomial k} {a u d L Q : ℕ}

theorem read (ho : outer k N u (ρ x) (ρ y))
    (div : ρ C ∣ ρ A) (jet : ρ x*ρ y=ρ A*(ρ C*ρ A))
    (hs : ∀ l, EndKill (ρ x) (ρ y) (ρ C*ρ A) (ρ A) (τ^l) ↔ L≤l)
    (hq : ∀ l, ArrKill (ρ x) (ρ y) (ρ A) (ρ A) (ρ C) (τ^l) ↔ Q≤l)
    (s : ℕ) (su : s≤u) : s₀^(N+s) ∣ x*y-C*A*A ↔ Q+s≤2*L := by
  by_cases ha : τ^u ∣ ρ A
  · rcases ho.2.2.2 with ox | oy
    · obtain ⟨Z,hz⟩ := (ox _).mpr ha
      have w := outer_x k N ox ho.1 hz (C:=ρ C) (y:=ρ y)
      exact outer_transfer k N ho.1 ox ho.2.2.1 Z hz jet
        (fun l => (hs l).symm.trans (w l).1) (fun l => (hq l).symm.trans (w l).2) s su
    · obtain ⟨Z,hz⟩ := (oy _).mpr ha
      have w := outer_y k N oy ho.1 hz (C:=ρ C) (x:=ρ x)
      rw [mul_comm x y]
      exact outer_transfer k N ho.1 oy ho.2.1 Z hz ((mul_comm _ _).trans jet)
        (fun l => (hs l).symm.trans (w l).1) (fun l => (hq l).symm.trans (w l).2) s su
  obtain ⟨a,an,oa⟩ := vord k N (ρ A)
  have au : a<u := lt_of_not_ge fun h => ha ((pow_dvd_pow _ h).trans ((oa _).mp (dvd_refl _)))
  obtain ⟨X,hx⟩ := (oa _).mpr ((pow_dvd_pow _ au.le).trans ho.2.1)
  obtain ⟨Y,hy⟩ := (oa _).mpr ((pow_dvd_pow _ au.le).trans ho.2.2.1)
  obtain ⟨d,hd,od⟩ := vord k N (ρ C-X*Y)
  exact (inner_transfer k N ho div oa au X Y hx hy od s su).trans
    (central k N hx hy oa an od hd ho jet hs hq s su).symm
end OddAll419
