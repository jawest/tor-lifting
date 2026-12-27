import UnivAll419
noncomputable section
namespace OddAll419
open Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 800000
variable {R : Type} [CommRing R]

open AToricHomologyTest419
variable (k : Type) [Field k]
local notation "J" => AToricJetSpecialize419.D k 2
local notation "τ" => AToricJetSpecialize419.t k 2

theorem square_zero : τ*τ=0 := by rw [←pow_two,t_nil]

theorem pair (w : J) (u : ℕ) (o : outer k 2 u 0 (τ*w)) (hu : 1≤u) :
    ∃ p : (0:J)*(τ*w)=τ^1*(τ^1*τ^1),
    (∀ l, kills (τ^l) (𝟙 (source k 2 1 1 1 p)) ↔ 1≤l) ∧
    (∀ l, kills (τ^l) (incl k 2 1 1 1 p) ↔ 1≤l) ∧
    (arc k 2 1 0 (τ*w) τ ↔ u=1) ∧
    (∀ M, reachesAt k 2 1 M 0 (τ*w) τ ↔ u=1 ∨ M≤3) := by
  have p : (0:J)*(τ*w)=τ^1*(τ^1*τ^1) := by rw [zero_mul,pow_one,square_zero,mul_zero]
  have oa : ordEq τ (τ^1) := by rw [pow_one];exact fun _ => Iff.rfl
  have od : ordEq (τ-0*w) (τ^1) := by rw [zero_mul,sub_zero];exact oa
  have hx : (0:J)=τ*0 := (mul_zero _).symm
  obtain ⟨l,_,sl⟩ := ex_exp k 2 (𝟙 (source k 2 1 1 1 p))
  have l1 : l=1 := inner_length k 2 hx (rfl : τ*w=τ*w) oa (by decide) od (fun j => by
    simpa only [pow_one] using (source_iff k 2 1 1 1 p j).symm.trans (sl j))
  subst l
  have sq : ∀ j, kills (τ^j) (incl k 2 1 1 1 p) ↔ 1≤j := by
    intro j
    rw [image_iff,pow_one,full_test k 2 hx rfl oa (by decide) od o
      (by rw [zero_mul,sub_zero,square_zero])]
    omega
  refine ⟨p,sl,sq,?_,?_⟩
  · rw [arc_iff k 2 (by decide) p o sl sq];omega
  · intro M
    rw [all_moduli k 2 (by decide) p o sl sq];omega

theorem length_two : arc k 2 1 0 τ τ ∧ ¬arc k 2 1 0 0 τ ∧
    (∀ M, reachesAt k 2 1 M 0 0 τ ↔ M≤3) := by
  have a : outer k 2 1 0 (τ*1) := by
    rw [mul_one]
    exact ⟨by decide,dvd_zero _,by rw [pow_one],.inr (by rw [pow_one];exact fun _ => Iff.rfl)⟩
  have b : outer k 2 2 0 (τ*0) := by
    rw [mul_zero]
    exact ⟨by decide,dvd_zero _,dvd_zero _,.inl (by rw [t_nil];exact fun _ => Iff.rfl)⟩
  obtain ⟨_,_,_,ha,_⟩ := pair k 1 1 a le_rfl
  obtain ⟨_,_,_,hb,hc⟩ := pair k 0 2 b (by decide)
  simpa using And.intro (ha.mpr rfl) (And.intro (mt hb.mp (by decide)) hc)
end OddAll419
