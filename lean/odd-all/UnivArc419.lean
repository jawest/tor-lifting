import UnivShift419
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



variable {u L Q i : ℕ} {x y z : AToricJetSpecialize419.D k N}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "R₀" => rep k N

def arc (i : ℕ) (x y z : J) : Prop :=
  ∃ X Y Z : PowerSeries k, T^N ∣ X-(R₀ x : PowerSeries k) ∧
    T^N ∣ Y-(R₀ y : PowerSeries k) ∧ T^N ∣ Z-(R₀ z : PowerSeries k) ∧ X*Y=Z^(2*i+1)

theorem approx (X : PowerSeries k) (M : ℕ) :
    ∃ p : P, T^M ∣ X-(p : PowerSeries k) := by
  refine ⟨∑ n ∈ Finset.range M, Polynomial.monomial n (PowerSeries.coeff k n X), ?_⟩
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro j hj
  rw [map_sub,Polynomial.coeff_coe,Polynomial.finset_sum_coeff]
  simp [Polynomial.coeff_monomial,hj]

theorem approximates (X : PowerSeries k) (hx : T^N ∣ X-(R₀ x : PowerSeries k)) (u : ℕ) :
    ∃ p : P, ρ p=x ∧ T^(N+u) ∣ X-(p : PowerSeries k) := by
  obtain ⟨p,h⟩ := approx k X (N+u)
  refine ⟨p,?_,h⟩
  have sub : T^N ∣ (p : PowerSeries k)-(R₀ x : PowerSeries k) := by
    rw [show (p : PowerSeries k)-(R₀ x : PowerSeries k)=
      (X-(R₀ x : PowerSeries k))-(X-(p : PowerSeries k)) by ring]
    exact dvd_sub hx ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans h)
  rw [←Polynomial.coe_sub,dvd_series,←jetker k N,map_sub,rep_spec,sub_eq_zero] at sub
  exact sub

theorem arc_approx (h : arc k N i x y z) (u : ℕ) :
    ∃ X Y Z : P, ρ X=x ∧ ρ Y=y ∧ ρ Z=z ∧ s₀^(N+u) ∣ X*Y-Z^(2*i+1) := by
  obtain ⟨A,B,C,ha,hb,hc,e⟩ := h
  obtain ⟨X,hx,dx⟩ := approximates k N A ha u
  obtain ⟨Y,hy,dy⟩ := approximates k N B hb u
  obtain ⟨Z,hz,dz⟩ := approximates k N C hc u
  refine ⟨X,Y,Z,hx,hy,hz,?_⟩
  let f := Ideal.Quotient.mk (Ideal.span {T^(N+u)})
  have eq (a b : PowerSeries k) : f a=f b ↔ T^(N+u) ∣ a-b :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  rw [←dvd_series,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_pow,←eq,
    map_mul,map_pow,←(eq _ _).mpr dx,←(eq _ _).mpr dy,←(eq _ _).mpr dz,←map_mul,←map_pow,e]
end OddAll419
