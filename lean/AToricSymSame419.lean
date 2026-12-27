import AToricSymH1419
import AToricShears419

namespace AToricSymSame419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricScalar419 AToricTransport419
open AToricAdjacentTor419 AToricAdjacentChain419 AToricJetSpecialize419 AToricJetSpecialize419
open AToricSymH1419 AToricShears419 AToricSymJets419 AToricSymTests419
universe u
variable (k : Type u) [Field k] (v : Bounds)
local notation "X₀" => AToricPeriodicExact419.Xc k
local notation "Y₀" => AToricPeriodicExact419.Yc k
local notation "Z₀" => AToricPeriodicExact419.Zc k
local notation "A₀" => Z₀^v.j
local notation "gg" => AToricPeriodicExact419.rel X₀ Y₀ A₀ (Z₀^v.g*A₀)
local notation "J" => AToricSymTests419.J v k
local notation "τ" => t k v.n
local notation "π" => fixedMk gg
local notation "H" => AToricSymJets419.geomHyp k v
local notation "P" => srcRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.2
local notation "Q'" => tgtRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.1
local notation "C₀" => AToricPeriodicExact419.Q gg
variable (c : AToricJetSpecialize419.D k v.n)

noncomputable abbrev sd := dif (π X₀) (π Y₀) (π (Z₀^v.g*A₀)) (π A₀)
noncomputable abbrev td := dif (π X₀) (π Y₀) (π A₀) (π (Z₀^v.g*A₀))

theorem sdSq : ∀ n, sd k v (n+1) ≫ sd k v n = 0 :=
  dif_square _ _ _ _ (fact gg X₀ Y₀ (Z₀^v.g*A₀) A₀ (rel_eq X₀ Y₀ A₀ A₀ (Z₀^v.g)))
theorem tdSq : ∀ n, td k v (n+1) ≫ td k v n = 0 :=
  dif_square _ _ _ _ (fact gg X₀ Y₀ A₀ (Z₀^v.g*A₀) rfl)

theorem sd_eq : transported (jet k v c) (sd k v) = diffSource (τ^v.a) (τ^v.s) c := by
  have hw : τ^v.a*τ^v.s = τ^v.b := (pow_add _ _ _).symm
  funext n
  by_cases hn : n%2=0
  · have e : sd k v n = matrix (-π (Z₀^v.g*A₀)) (-π Y₀) (π X₀) (π A₀) := by simp [sd,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffSource,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hw]
  · have e : sd k v n = matrix (π A₀) (π Y₀) (-π X₀) (-π (Z₀^v.g*A₀)) := by simp [sd,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffSource,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hw]

theorem td_eq : transported (jet k v c) (td k v) = diffTarget (τ^v.a) (τ^v.s) c := by
  have hw : τ^v.a*τ^v.s = τ^v.b := (pow_add _ _ _).symm
  funext n
  by_cases hn : n%2=0
  · have e : td k v n = matrix (-π A₀) (-π Y₀) (π X₀) (π (Z₀^v.g*A₀)) := by simp [td,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffTarget,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hw]
  · have e : td k v n = matrix (π (Z₀^v.g*A₀)) (π Y₀) (-π X₀) (-π A₀) := by simp [td,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffTarget,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hw]

theorem sdJSq (n : ℕ) : diffSource (τ^v.a) (τ^v.s) c (n+1) ≫ diffSource (τ^v.a) (τ^v.s) c n = 0 := by
  rw [← sd_eq]
  exact transport_square (jet k v c) (sd k v) (sdSq k v) n
theorem tdJSq (n : ℕ) : diffTarget (τ^v.a) (τ^v.s) c (n+1) ≫ diffTarget (τ^v.a) (τ^v.s) c n = 0 := by
  rw [← td_eq]
  exact transport_square (jet k v c) (td k v) (tdSq k v) n

private theorem chain_eq {d e : ℕ → (F J ⟶ F J)} (h : d=e)
    (sq : ∀ n, d (n+1) ≫ d n = 0) (sq' : ∀ n, e (n+1) ≫ e n = 0) :
    ChainComplex.of (fun _ : ℕ => F J) d sq = ChainComplex.of (fun _ : ℕ => F J) e sq' := by
  subst e
  rfl

noncomputable def srcIndividual (n : ℕ) :
    ((scalarFunctor k v 0).leftDerived n).obj (ModuleCat.of C₀ (FI gg X₀ (Z₀^v.g*A₀))) ≅
    ((scalarFunctor k v 1).leftDerived n).obj (ModuleCat.of C₀ (FI gg X₀ (Z₀^v.g*A₀))) :=
  AToricTransport419.derivedComparison (jet k v 0) (sd k v) (sdSq k v) P rfl n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat J) _ n).mapIso
      (eqToIso (chain_eq k v (sd_eq k v 0) _ (sdJSq k v 0)) ≪≫
        sources_iso (τ^v.a) (τ^v.s) (sdJSq k v 0) (sdJSq k v 1) (by rw [← pow_add,← pow_add]; exact power_zero v k _ (shear_bound v)) ≪≫
        (eqToIso (chain_eq k v (sd_eq k v 1) _ (sdJSq k v 1))).symm) ≪≫
    (AToricTransport419.derivedComparison (jet k v 1) (sd k v) (sdSq k v) P rfl n).symm

noncomputable def tgtIndividual (n : ℕ) :
    ((scalarFunctor k v 0).leftDerived n).obj (ModuleCat.of C₀ (FI gg X₀ A₀)) ≅
    ((scalarFunctor k v 1).leftDerived n).obj (ModuleCat.of C₀ (FI gg X₀ A₀)) :=
  AToricTransport419.derivedComparison (jet k v 0) (td k v) (tdSq k v) Q' rfl n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat J) _ n).mapIso
      (eqToIso (chain_eq k v (td_eq k v 0) _ (tdJSq k v 0)) ≪≫
        targets_iso (τ^v.a) (τ^v.s) (tdJSq k v 0) (tdJSq k v 1) (by rw [← pow_add,← pow_add]; exact power_zero v k _ (shear_bound v)) ≪≫
        (eqToIso (chain_eq k v (td_eq k v 1) _ (tdJSq k v 1))).symm) ≪≫
    (AToricTransport419.derivedComparison (jet k v 1) (td k v) (tdSq k v) Q' rfl n).symm


/-- The separately base-changed projective resolutions are chain-isomorphic,
not just isomorphic after applying homology. -/
noncomputable def srcComplexIso :
    (mappedFunctor k v 0).obj (P).complex ≅ (mappedFunctor k v 1).obj (P).complex :=
  complexComparison (jet k v 0) (sd k v) (sdSq k v) ≪≫
    eqToIso (chain_eq k v (sd_eq k v 0) _ (sdJSq k v 0)) ≪≫
    sources_iso (τ^v.a) (τ^v.s) (sdJSq k v 0) (sdJSq k v 1)
      (by rw [← pow_add,← pow_add]; exact power_zero v k _ (shear_bound v)) ≪≫
    (eqToIso (chain_eq k v (sd_eq k v 1) _ (sdJSq k v 1))).symm ≪≫
    (complexComparison (jet k v 1) (sd k v) (sdSq k v)).symm

noncomputable def tgtComplexIso :
    (mappedFunctor k v 0).obj (Q').complex ≅ (mappedFunctor k v 1).obj (Q').complex :=
  complexComparison (jet k v 0) (td k v) (tdSq k v) ≪≫
    eqToIso (chain_eq k v (td_eq k v 0) _ (tdJSq k v 0)) ≪≫
    targets_iso (τ^v.a) (τ^v.s) (tdJSq k v 0) (tdJSq k v 1)
      (by rw [← pow_add,← pow_add]; exact power_zero v k _ (shear_bound v)) ≪≫
    (eqToIso (chain_eq k v (td_eq k v 1) _ (tdJSq k v 1))).symm ≪≫
    (complexComparison (jet k v 1) (td k v) (tdSq k v)).symm

#print axioms srcComplexIso
#print axioms tgtComplexIso
#print axioms srcIndividual
#print axioms tgtIndividual
end AToricSymSame419
