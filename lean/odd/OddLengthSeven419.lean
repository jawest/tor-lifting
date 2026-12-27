import OddThreshold419
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Field.ZMod

namespace OddLengthSeven419
open OddCentral419 OddThreshold419
open Polynomial
universe u
variable (k : Type u) [Field k]
abbrev P := Polynomial k
abbrev I := Ideal.span ({(X : P k)^7} : Set (P k))
abbrev B := P k ⧸ I k
abbrev mk : P k →+* B k := Ideal.Quotient.mk _
noncomputable def t : B k := mk k X

theorem t_nil : t k ^ 7 = 0 := by
  rw [t,←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem t_nonzero6 : t k ^ 6 ≠ 0 := by
  rw [t,←map_pow]
  intro h
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hh := (Polynomial.X_pow_dvd_iff.mp hd) 6 (by decide)
  simp at hh

theorem ann_three (v : B k) : t k^3*v=0 ↔ ∃ w : B k, v=t k^4*w := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective v
    change mk k a=v at ha
    rw [←ha,t,←map_pow,←map_mul] at h
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hh : (X : P k)^3*a = X^3*(X^4*c) := by
      rw [hc,←mul_assoc,←pow_add]
    have ha' := mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_ne_zero : (X : P k)≠0)) hh
    refine ⟨mk k c,?_⟩
    rw [←ha,ha',map_mul,map_pow,t]
  · rintro ⟨w,rfl⟩
    rw [←mul_assoc,←pow_add,t_nil,zero_mul]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "D" => B (ZMod 2)
local notation "τ" => t (ZMod 2)
local notation "p" => z τ
local notation "χ" => ux τ

theorem two_zero : (2:D)=0 := by
  let c := (mk (ZMod 2)).comp (Polynomial.C : ZMod 2 →+* P (ZMod 2))
  have h : (2:ZMod 2)=0 := by decide
  have hc := congrArg c h
  simpa only [map_ofNat,map_zero] using hc

/-- The four matrix presentations of the two separate periodic fibers
have the same diagonal models, even before taking homology. -/
theorem same_individual_periodic_models :
    Nonempty (AlternatingIso (above p χ (yg τ) p)
      (aboveAdj p χ (yg τ) p) (diag (-p) 0) (diag 0 (-p))) ∧
    Nonempty (AlternatingIso (above p χ (yb τ) p)
      (aboveAdj p χ (yb τ) p) (diag (-p) 0) (diag 0 (-p))) ∧
    Nonempty (AlternatingIso (below p χ (yg τ) p)
      (belowAdj p χ (yg τ) p) (diag 0 p) (diag p 0)) ∧
    Nonempty (AlternatingIso (below p χ (yb τ) p)
      (belowAdj p χ (yb τ) p) (diag 0 p) (diag p 0)) :=
  two_complexes_match τ two_zero (t_nil _)

theorem diagonal_arrow_distinguishes :
    checkedKills p χ (yg τ) p (τ^2) ∧ ¬checkedKills p χ (yb τ) p (τ^2) ∧
    ¬checkedKills p χ (yg τ) p τ ∧ checkedKills p χ (yb τ) p (τ^3) :=
  ⟨arrow_good τ (t_nil _) (ann_three _),bad_not_two τ two_zero (t_nonzero6 _) (t_nil _),
     good_not_one τ (t_nonzero6 _),arrow_bad τ two_zero (t_nil _) (ann_three _)⟩

theorem evaluated_coordinates :
    (τ^4 = p*χ) ∧ (τ^5+τ^6=p*yg τ) ∧ (τ^5=p*yb τ) := by
  obtain ⟨h1,h2,h3⟩ := factors τ two_zero (t_nil _)
  exact ⟨h1.symm,h2.symm,h3.symm⟩

#print axioms t_nil
#print axioms t_nonzero6
#print axioms ann_three
#print axioms same_individual_periodic_models
#print axioms diagonal_arrow_distinguishes
#print axioms evaluated_coordinates
end OddLengthSeven419
