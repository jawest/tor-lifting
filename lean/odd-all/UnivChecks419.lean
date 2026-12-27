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

theorem both_hidden (hi : 0 < i) (Z : P) (p : (0:J)*0=(ρ Z)^i*((ρ Z)^1*(ρ Z)^i)) :
    arc k N i 0 0 (ρ Z) ↔ s₀^(N+N) ∣ Z^(2*i+1) := by
  have o : outer k N N 0 0 := ⟨le_rfl,dvd_zero _,dvd_zero _,.inl (by rw [t_nil];exact fun _ => Iff.rfl)⟩
  obtain ⟨l,_,sl⟩ := ex_exp k N (𝟙 (source k N i i 1 p))
  obtain ⟨q,_,sq⟩ := ex_exp k N (incl k N i i 1 p)
  have e := detector k N hi p o sl sq 0 0 Z (map_zero _) (map_zero _) rfl N le_rfl
  rw [zero_mul,zero_sub,dvd_neg] at e
  exact (arc_iff k N hi p o sl sq).trans e.symm

theorem z_hidden (hi : 0 < i) (p : x*y=(0:J)^i*(0^1*0^i)) :
    arc k N i x y 0 ↔ x=0 ∨ y=0 := by
  obtain ⟨u,o⟩ := ex_outer k N x y
  obtain ⟨l,_,sl⟩ := ex_exp k N (𝟙 (source k N i i 1 p))
  obtain ⟨q,_,sq⟩ := ex_exp k N (incl k N i i 1 p)
  have e := detector k N hi p o sl sq (R₀ x) (R₀ y) 0 (rep_spec k N x)
    (rep_spec k N y) (map_zero _) u le_rfl
  rw [zero_pow (by omega : 2*i+1≠0),sub_zero] at e
  rw [arc_iff k N hi p o sl sq,←e]
  have factor (a b : J) (oa : ordEq a (τ^u)) :
      s₀^(N+u) ∣ R₀ a*R₀ b → a=0 ∨ b=0 := by
    by_cases hu : u<N
    · obtain ⟨d,_,od⟩ := vord k N b
      rw [product k N hu (p:=R₀ a) (E:=R₀ b) (d:=d)
        (by rw [rep_spec];exact oa) (by rw [rep_spec];exact od) u le_rfl]
      intro h
      have hd := (od _).mp (dvd_refl _)
      rw [t_power_zero k (by omega : N≤d),zero_dvd_iff] at hd
      exact .inr hd
    · have h := (oa _).mp (dvd_refl _)
      rw [t_power_zero k (le_of_not_gt hu),zero_dvd_iff] at h
      exact fun _ => .inl h
  constructor
  · rcases o.2.2.2 with ox|oy
    · exact factor x y ox
    · rw [mul_comm,or_comm]
      exact factor y x oy
  · have f : s₀^N ∣ R₀ (0:J) := (jetker k N _).mp (rep_spec k N 0)
    rintro (rfl|rfl)
    · rw [pow_add]
      exact mul_dvd_mul f ((low_div k N o.1).mpr (by rw [rep_spec];exact o.2.2.1))
    · rw [pow_add,mul_comm (R₀ x)]
      exact mul_dvd_mul f ((low_div k N o.1).mpr (by rw [rep_spec];exact o.2.1))

theorem zero_jet (hi : 0 < i) : arc k N i 0 0 0 :=
  (z_hidden k N hi (x:=0) (y:=0) (by simp)).mpr (.inl rfl)

end OddAll419
