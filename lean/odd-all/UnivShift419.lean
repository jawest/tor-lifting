import UnivBounds419
import AsymSeries419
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

theorem div_iff {p : P} {d : ℕ} (h : ordEq (ρ p) (τ^d)) (m : ℕ) (hm : m≤N) :
    s₀^m ∣ p ↔ m≤d :=
  trunc_test k N ρ rfl (jetker k N) Polynomial.X_ne_zero h m hm

theorem low_div {p : P} {u : ℕ} (hu : u≤N) :
    s₀^u ∣ p ↔ τ^u ∣ ρ p := by
  obtain ⟨d,_,h⟩ := vord k N (ρ p)
  rw [div_iff k N h u hu,divides k N (show ordEq (τ^u) (τ^u) from fun _ => Iff.rfl) h]
  rw [min_eq_right hu]

theorem extract {p : P} {a : ℕ} (ha : a<N) (op : ordEq (ρ p) (τ^a)) :
    ∃ U : P, p=s₀^a*U ∧ U.coeff 0≠0 := by
  obtain ⟨U,hU⟩ := (div_iff k N op a ha.le).mpr le_rfl
  refine ⟨U,hU,fun h => ?_⟩
  have e : s₀^1 ∣ U := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    rw [show i=0 by omega,h]
  have bad : a+1≤a := (div_iff k N op (a+1) ha).mp (by
    rw [hU,pow_add]
    exact mul_dvd_mul (dvd_refl _) e)
  omega

theorem times_unit {p U : P} {d : ℕ} (h : ordEq (ρ p) (τ^d))
    (hu : IsUnit (ρ U)) : ordEq (ρ (U*p)) (τ^d) := by
  rw [map_mul,mul_comm]
  obtain ⟨v,hv⟩ := hu
  rw [←hv]
  exact fun a => (unit_ord _ v a).trans (h a)

theorem shift {p : P} {b d : ℕ} (od : ordEq (ρ p) (τ^d))
    (s : ℕ) (safe : s≤b ∨ d<N) :
    s₀^(N+s) ∣ s₀^b*p ↔ N+s≤b+d := by
  by_cases hb : N+s≤b
  · exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow _ hb) _) (by omega)
  have rew : s₀^(N+s) = s₀^b * s₀^(N+s-b) := by
    rw [←pow_add,Nat.add_sub_of_le (by omega)]
  rw [rew,mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)]
  by_cases lo : N+s-b≤N
  · rw [div_iff k N od _ lo];omega
  · exact iff_of_false (fun h => by
      have := (div_iff k N od N le_rfl).mp
        ((pow_dvd_pow s₀ (show N≤N+s-b by omega)).trans h)
      omega) (by omega)

theorem product {p E : P} {a d : ℕ}
    (ha : a<N) (op : ordEq (ρ p) (τ^a)) (od : ordEq (ρ E) (τ^d))
    (s : ℕ) (sa : s≤a) : s₀^(N+s) ∣ p*E ↔ N+s≤a+d := by
  obtain ⟨U,hU,hu⟩ := extract k N ha op
  rw [hU,mul_assoc]
  exact shift k N (times_unit k N od (AToricPlateauVal419.jetUnit k N U hu)) s (.inl sa)

theorem square {p E : P} {a d : ℕ}
    (ha : a<N) (op : ordEq (ρ p) (τ^a)) (od : ordEq (ρ E) (τ^d))
    (s : ℕ) (safe : s≤2*a ∨ d<N) : s₀^(N+s) ∣ p*p*E ↔ N+s≤2*a+d := by
  obtain ⟨U,hU,hu⟩ := extract k N ha op
  have e : p*p*E=s₀^(2*a)*((U*U)*E) := by rw [hU,two_mul,pow_add]; ring
  have unit := AToricPlateauVal419.jetUnit k N U hu
  rw [e]
  exact shift k N (times_unit k N od (U:=U*U) (by rw [map_mul];exact unit.mul unit)) s safe
end OddAll419
