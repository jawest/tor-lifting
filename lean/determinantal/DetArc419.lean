import DetLifts419
import Mathlib.RingTheory.PowerSeries.Basic
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

open AToricJetSpecialize419 AToricPlateauRing419
variable (k : Type) [Field k] (N : ℕ) (a : ι → ℕ)
local notation "J" => D k N
local notation "τ" => t k N

local notation "P" => Polynomial k
local notation "ρ" => jetMk k N
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "R₀" => rep k N
variable {x : AToricJetSpecialize419.D k N}
theorem dvd_series (d : Polynomial k) (n : ℕ) :
    T^n ∣ (d : PowerSeries k) ↔ Polynomial.X^n ∣ d := by
  rw [PowerSeries.X_pow_dvd_iff,Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_coe]

theorem jetker (a : Polynomial k) :
    jetMk k N a=0 ↔ (Polynomial.X)^N ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton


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


def arc (Y : Matrix ι ι J) : Prop :=
  ∃ X : Matrix ι ι (PowerSeries k),
    (∀ i j, T^N ∣ X i j - (R₀ (Y i j) : PowerSeries k)) ∧ X.det = 0

variable (Y : Matrix ι ι (D k N))
theorem series (g : polynomialArc k N Y) : arc k N Y := by
  obtain ⟨X,rfl,h⟩ := g
  let f : P →+* PowerSeries k := Polynomial.coeToPowerSeries.ringHom
  refine ⟨f.mapMatrix X,?_,by rw [←RingHom.map_det,h,map_zero]⟩
  intro i j
  change T^N ∣ (X i j : PowerSeries k) - (R₀ (ρ (X i j)) : PowerSeries k)
  rw [←Polynomial.coe_sub,dvd_series,←jetker k N,map_sub,rep_spec,sub_self]

theorem reach_of_arc (g : arc k N Y) (M : ℕ) : reaches k N Y M := by
  obtain ⟨X,h,hx⟩ := g
  choose Z e d using fun i j => approximates k N (X i j) (h i j) M
  let A : Matrix ι ι P := Z
  refine ⟨A,Matrix.ext e,?_⟩
  let f := Ideal.Quotient.mk (Ideal.span {T^(N+M)})
  let w : P →+* PowerSeries k := Polynomial.coeToPowerSeries.ringHom
  have eq : f.mapMatrix X=f.mapMatrix (w.mapMatrix A) := by
    apply Matrix.ext;intro i j
    exact (Ideal.Quotient.eq.trans Ideal.mem_span_singleton).mpr (d i j)
  have z : f (w A.det)=0 := by rw [RingHom.map_det,RingHom.map_det,←eq,←RingHom.map_det,hx,map_zero]
  have b := (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).mp z
  exact (dvd_series _ _ _).mp ((pow_dvd_pow _ (Nat.le_add_left _ _)).trans b)
end Det419
