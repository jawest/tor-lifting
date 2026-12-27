import UnivDetect419
import UnivSolve419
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

theorem ex_outer (x y : J) : ∃ u, outer k N u x y := by
  obtain ⟨a,ha,oa⟩ := vord k N x
  obtain ⟨b,hb,ob⟩ := vord k N y
  have dx := (oa _).mp (dvd_refl _)
  have dy := (ob _).mp (dvd_refl _)
  rcases le_total a b with h|h
  · exact ⟨a,ha,dx,(pow_dvd_pow _ h).trans dy,.inl oa⟩
  · exact ⟨b,hb,(pow_dvd_pow _ h).trans dx,dy,.inr ob⟩

theorem outer_unique {v : ℕ} (hu : outer k N u x y) (hv : outer k N v x y) : u=v := by
  have a := bound_ord k N hu hv.2.1 hv.2.2.1
  have b := bound_ord k N hv hu.2.1 hu.2.2.1
  rw [min_eq_right hv.1] at a
  rw [min_eq_right hu.1] at b
  exact le_antisymm b a

theorem ex_exp {M W : ModuleCat.{0} J} (f : M ⟶ W) :
    ∃ r ≤ N, ∀ l, kills (τ^l) f ↔ r≤l := by
  classical
  have hn : kills (τ^N) f := by
    intro v
    rw [t_power_zero k (le_refl N)]
    exact zero_smul J (f v)
  have ex : ∃ r : ℕ, kills (τ^r) f := ⟨N,hn⟩
  refine ⟨Nat.find ex,Nat.find_min' ex hn,fun l => ⟨Nat.find_min' ex,?_⟩⟩
  intro h v
  obtain ⟨c,hc⟩ := pow_dvd_pow τ h
  rw [hc,mul_comm,mul_smul,Nat.find_spec ex v,smul_zero]

variable (hi : 0 < i) (p : x*y=z^i*(z^1*z^i)) (ho : outer k N u x y)
    (hs : ∀ l, kills ((t k N)^l) (𝟙 (source k N i i 1 p)) ↔ L≤l)
    (hq : ∀ l, kills ((t k N)^l) (incl k N i i 1 p) ↔ Q≤l)
include hi p ho hs hq

theorem arc_iff : arc k N i x y z ↔ Q+u≤2*L := by
  constructor
  · exact fun e => (at_window k N hi p ho hs hq u le_rfl).mp (arc_approx k N e u)
  · intro b
    exact solve k N ho ((detector k N hi p ho hs hq _ _ _ (rep_spec k N x)
      (rep_spec k N y) (rep_spec k N z) u le_rfl).mpr b)

theorem all_moduli (M : ℕ) : reachesAt k N i M x y z ↔ Q+u≤2*L ∨ M≤N+2*L-Q := by
  by_cases test : Q+u≤2*L
  · have arc0 := (arc_iff k N hi p ho hs hq).mpr test
    obtain ⟨X,Y,Z,hx,hy,hz,d⟩ := arc_approx k N arc0 M
    exact iff_of_true ⟨X,Y,Z,hx,hy,hz,(pow_dvd_pow _ (by omega : M≤N+M)).trans d⟩ (.inl test)
  rw [last_modulus k N hi p ho hs hq (by omega), or_iff_right test]

omit ho hs hq in
theorem all_jets :
    ∃ u L Q, outer k N u x y ∧
      (∀ l, kills (τ^l) (𝟙 (source k N i i 1 p)) ↔ L≤l) ∧
      (∀ l, kills (τ^l) (incl k N i i 1 p) ↔ Q≤l) ∧
      (arc k N i x y z ↔ Q+u≤2*L) ∧
      (∀ M, reachesAt k N i M x y z ↔ Q+u≤2*L ∨ M≤N+2*L-Q) := by
  obtain ⟨u,ou⟩ := ex_outer k N x y
  obtain ⟨l,_,sl⟩ := ex_exp k N (𝟙 (source k N i i 1 p))
  obtain ⟨q,_,sq⟩ := ex_exp k N (incl k N i i 1 p)
  exact ⟨u,l,q,ou,sl,sq,arc_iff k N hi p ou sl sq,all_moduli k N hi p ou sl sq⟩
end OddAll419
