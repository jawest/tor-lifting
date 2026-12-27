import AToricMixedSame419
import AToricMixedTor419
import AToricMixedArc419

namespace AToricMixedFamily419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricScalar419
open AToricAdjacentTor419 AToricAdjacentChain419 AToricJetSpecialize419
open AToricHomologyTest419 AToricMixedH1419 AToricMixedJets419 AToricSymTests419
open AToricMixedSame419 AToricMixedTor419 AToricMixedArc419 AToricSymFormalArc419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "X₀" => AToricPeriodicExact419.Xc k
local notation "Y₀" => AToricPeriodicExact419.Yc k
local notation "Z₀" => AToricPeriodicExact419.Zc k
local notation "A₀" => Z₀^p.j
local notation "gg" => AToricPeriodicExact419.rel X₀ Y₀ A₀ (Z₀^p.g*A₀)
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n
local notation "H" => AToricMixedJets419.geomHyp k p
local notation "P" => srcRes X₀ Y₀ A₀ A₀ (Z₀^p.g) H.1 H.2.1 H.2.2.2
local notation "Q'" => tgtRes X₀ Y₀ A₀ A₀ (Z₀^p.g) H.1 H.2.1 H.2.2.1
noncomputable abbrev good := mapOnScaleTor k p 1 1 1
noncomputable abbrev bad := mapOnScaleTor k p 1 (1+τ) 1

theorem good_kills (i : ℕ) : kills (τ^(p.r+i)) (good k p) := by
  change kills (τ^(p.r+i)) (mapOnScaleTor k p 1 1 1)
  rw [shift_iff]
  simp

theorem bad_kills (i : ℕ) : kills (τ^(p.r+i)) (bad k p) ↔ p.e ≤ i + 1 := by
  change kills (τ^(p.r+i)) (mapOnScaleTor k p 1 (1+τ) 1) ↔ p.e ≤ i + 1
  rw [shift_iff,one_mul,add_sub_cancel_left,← pow_succ]
  constructor
  · rintro ⟨w,hw⟩
    by_contra h
    have hen : p.e ≤ p.n := by unfold Bounds.n; omega
    have hi : i+1<p.n := (Nat.lt_of_not_ge h).trans_le hen
    have hc := congrArg (fun a : J => coeff k p.n a ⟨i+1,hi⟩) hw
    change coeff k p.n (τ^(i+1)) _ = coeff k p.n (τ^p.e*w) _ at hc
    rw [coeff_tpow,if_pos rfl,coeff_shift,if_neg h] at hc
    exact one_ne_zero hc
  · exact pow_dvd_pow _

theorem same_through_leading (i : Fin p.n) (hi : i.val≤p.b) :
    coeff k p.n ((1+τ)*τ^p.b) i=coeff k p.n (τ^p.b) i := by
  have h : (1+τ)*τ^p.b=τ^p.b+τ^(p.b+1) := by rw [pow_succ]; ring
  rw [h,coeff_add,coeff_tpow k p.n (p.b+1),if_neg,add_zero]
  omega

theorem leading_value : coeff k p.n ((1+τ)*τ^p.b) ⟨p.b,b_lt p⟩=1 := by
  rw [same_through_leading k p _ le_rfl,coeff_tpow,if_pos rfl]

theorem arrow_noniso (he : 1<p.e) :
    IsEmpty (Arrow.mk (good k p) ≅ Arrow.mk (bad k p)) := by
  refine ⟨fun e => ?_⟩
  have h := kills_congr ((Arrow.leftFunc : Arrow (ModuleCat J) ⥤ ModuleCat J).mapIso e)
    ((Arrow.rightFunc : Arrow (ModuleCat J) ⥤ ModuleCat J).mapIso e) (τ^(p.r+0))
    (good k p) (bad k p) e.hom.w.symm
  exact (Nat.not_le_of_gt he) ((bad_kills k p 0).mp (h.mp (good_kills k p 0)))

/-- Equal coordinate orders and leading coefficients, chain-isomorphic
individual derived pullbacks, but unequal Tor arrows and arc liftability. -/
theorem same_leading_family (he : 1<p.e) :
    Nonempty ((mappedFunctor k p 1 1).obj (P).complex ≅ (mappedFunctor k p 1 (1+τ)).obj (P).complex) ∧
    Nonempty ((mappedFunctor k p 1 1).obj (Q').complex ≅ (mappedFunctor k p 1 (1+τ)).obj (Q').complex) ∧
    (∀ i : Fin p.n, i.val≤p.b → coeff k p.n ((1+τ)*τ^p.b) i=coeff k p.n (τ^p.b) i) ∧
    (coeff k p.n (τ^p.b) ⟨p.b,b_lt p⟩=1 ∧ coeff k p.n (τ^p.q) ⟨p.q,q_lt p⟩=1) ∧
    IsEmpty (Arrow.mk (good k p) ≅ Arrow.mk (bad k p)) ∧
    formalArc k p 1 ∧
    (¬ ∃ x y z : PowerSeries k, (PowerSeries.X : PowerSeries k)^p.n ∣ x-PowerSeries.X^p.b ∧
      (PowerSeries.X : PowerSeries k)^p.n ∣ y-PowerSeries.X^p.b*(1+PowerSeries.X) ∧
      (PowerSeries.X : PowerSeries k)^p.n ∣ z-PowerSeries.X^p.q ∧ x*y=z^p.m) ∧
    (∀ L, finitePerturbed k p L ↔ L≤2*p.b+1) :=
  ⟨⟨srcIsoPair k p 1 1 1 (1+τ)⟩,⟨tgtIsoPair k p 1 1 1 (1+τ)⟩,same_through_leading k p,
    ⟨by rw [coeff_tpow,if_pos rfl],by rw [coeff_tpow,if_pos rfl]⟩,
    arrow_noniso k p he,unit_arc k p,not_exact_perturbed k p he,finitePerturbed_iff k p he⟩

theorem same_leading_bounds (m : ℕ) (hm : 3≤m) :
    ∃ p : Bounds, p.m=m ∧ 1<p.e := by
  obtain ⟨p,hp,_,he⟩ := AToricSymDepth419.bounds_for_exponent m hm 2 2 (by decide) (by decide) le_rfl
  exact ⟨p,hp,by omega⟩


def quartic : Bounds := ⟨1,2,1,2,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem quartic_regression :
    quartic.m=4 ∧ quartic.n=6 ∧ finitePerturbed k quartic 9 ∧ ¬finitePerturbed k quartic 10 ∧
    kills (1 : AToricSymTests419.J quartic k) (good k quartic) ∧
    ¬kills (1 : AToricSymTests419.J quartic k) (bad k quartic) ∧
    kills (t k quartic.n) (bad k quartic) := by
  refine ⟨rfl,rfl,(finitePerturbed_iff k quartic (by decide) 9).mpr (by decide),
    fun h => (by decide : ¬ 10≤2*quartic.b+1) ((finitePerturbed_iff k quartic (by decide) 10).mp h),?_,?_,?_⟩
  · have h := good_kills k quartic 0
    change kills (t k quartic.n ^ 0) (good k quartic) at h
    simpa only [pow_zero] using h
  · intro h
    have h' : kills (t k quartic.n ^ (quartic.r+0)) (bad k quartic) := by
      change kills (t k quartic.n ^ 0) (bad k quartic)
      simpa only [pow_zero] using h
    exact (by decide : ¬ quartic.e ≤ 0+1) ((bad_kills k quartic 0).mp h')
  · have h := (bad_kills k quartic 1).mpr (by decide)
    change kills (t k quartic.n ^ 1) (bad k quartic) at h
    simpa only [pow_one] using h

#print axioms quartic_regression
#print axioms good_kills
#print axioms bad_kills
#print axioms same_through_leading
#print axioms leading_value
#print axioms arrow_noniso
#print axioms same_leading_family
#print axioms same_leading_bounds
end AToricMixedFamily419
