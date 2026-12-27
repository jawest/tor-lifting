import AToricMixedH1419
import AToricMixedShear419

namespace AToricMixedSame419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricScalar419 AToricTransport419
open AToricAdjacentTor419 AToricAdjacentChain419 AToricJetSpecialize419 AToricJetSpecialize419
open AToricMixedH1419 AToricMixedShear419 AToricMixedJets419 AToricSymTests419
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
local notation "H" => AToricMixedJets419.geomHyp k v
local notation "P" => srcRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.2
local notation "Q'" => tgtRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.1
local notation "C₀" => AToricPeriodicExact419.Q gg
variable (cx cy : AToricJetSpecialize419.D k v.n)

noncomputable abbrev sd := dif (π X₀) (π Y₀) (π (Z₀^v.g*A₀)) (π A₀)
noncomputable abbrev td := dif (π X₀) (π Y₀) (π A₀) (π (Z₀^v.g*A₀))

theorem sdSq : ∀ n, sd k v (n+1) ≫ sd k v n = 0 :=
  dif_square _ _ _ _ (fact gg X₀ Y₀ (Z₀^v.g*A₀) A₀ (rel_eq X₀ Y₀ A₀ A₀ (Z₀^v.g)))
theorem tdSq : ∀ n, td k v (n+1) ≫ td k v n = 0 :=
  dif_square _ _ _ _ (fact gg X₀ Y₀ A₀ (Z₀^v.g*A₀) rfl)

theorem sd_eq : transported (jet k v cx cy) (sd k v) = diffSource (τ^v.a) (τ^v.s) cx cy := by
  have hw : τ^v.a*τ^v.s = τ^v.b := (pow_add _ _ _).symm
  funext n
  by_cases hn : n%2=0
  · have e : sd k v n = matrix (-π (Z₀^v.g*A₀)) (-π Y₀) (π X₀) (π A₀) := by simp [sd,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffSource,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hw]
  · have e : sd k v n = matrix (π A₀) (π Y₀) (-π X₀) (-π (Z₀^v.g*A₀)) := by simp [sd,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffSource,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hw]

theorem td_eq : transported (jet k v cx cy) (td k v) = diffTarget (τ^v.a) (τ^v.s) cx cy := by
  have hw : τ^v.a*τ^v.s = τ^v.b := (pow_add _ _ _).symm
  funext n
  by_cases hn : n%2=0
  · have e : td k v n = matrix (-π A₀) (-π Y₀) (π X₀) (π (Z₀^v.g*A₀)) := by simp [td,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffTarget,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hw]
  · have e : td k v n = matrix (π (Z₀^v.g*A₀)) (π Y₀) (-π X₀) (-π A₀) := by simp [td,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffTarget,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hw]

theorem sdJSq (n : ℕ) : diffSource (τ^v.a) (τ^v.s) cx cy (n+1) ≫ diffSource (τ^v.a) (τ^v.s) cx cy n = 0 := by
  rw [← sd_eq]
  exact transport_square (jet k v cx cy) (sd k v) (sdSq k v) n
theorem tdJSq (n : ℕ) : diffTarget (τ^v.a) (τ^v.s) cx cy (n+1) ≫ diffTarget (τ^v.a) (τ^v.s) cx cy n = 0 := by
  rw [← td_eq]
  exact transport_square (jet k v cx cy) (td k v) (tdSq k v) n

private theorem chain_eq {d e : ℕ → (F J ⟶ F J)} (h : d=e)
    (sq : ∀ n, d (n+1) ≫ d n = 0) (sq' : ∀ n, e (n+1) ≫ e n = 0) :
    ChainComplex.of (fun _ : ℕ => F J) d sq = ChainComplex.of (fun _ : ℕ => F J) e sq' := by
  subst e
  rfl


noncomputable def srcIsoFromZero :
    (mappedFunctor k v 0 0).obj (P).complex ≅ (mappedFunctor k v cx cy).obj (P).complex :=
  complexComparison (jet k v 0 0) (sd k v) (sdSq k v) ≪≫
    eqToIso (chain_eq k v (sd_eq k v 0 0) _ (sdJSq k v 0 0)) ≪≫
    srcIso (τ^v.a) (τ^v.s) cx cy (sdJSq k v 0 0) (sdJSq k v cx cy)
      (by rw [← pow_add,← pow_add]; exact power_zero v k _ (shear_bound v)) ≪≫
    (eqToIso (chain_eq k v (sd_eq k v cx cy) _ (sdJSq k v cx cy))).symm ≪≫
    (complexComparison (jet k v cx cy) (sd k v) (sdSq k v)).symm

noncomputable def tgtIsoFromZero :
    (mappedFunctor k v 0 0).obj (Q').complex ≅ (mappedFunctor k v cx cy).obj (Q').complex :=
  complexComparison (jet k v 0 0) (td k v) (tdSq k v) ≪≫
    eqToIso (chain_eq k v (td_eq k v 0 0) _ (tdJSq k v 0 0)) ≪≫
    tgtIso (τ^v.a) (τ^v.s) cx cy (tdJSq k v 0 0) (tdJSq k v cx cy)
      (by rw [← pow_add,← pow_add]; exact power_zero v k _ (shear_bound v)) ≪≫
    (eqToIso (chain_eq k v (td_eq k v cx cy) _ (tdJSq k v cx cy))).symm ≪≫
    (complexComparison (jet k v cx cy) (td k v) (tdSq k v)).symm

noncomputable def srcIsoPair (ax ay bx by' : J) :
    (mappedFunctor k v ax ay).obj (P).complex ≅ (mappedFunctor k v bx by').obj (P).complex :=
  (srcIsoFromZero k v ax ay).symm ≪≫ srcIsoFromZero k v bx by'

noncomputable def tgtIsoPair (ax ay bx by' : J) :
    (mappedFunctor k v ax ay).obj (Q').complex ≅ (mappedFunctor k v bx by').obj (Q').complex :=
  (tgtIsoFromZero k v ax ay).symm ≪≫ tgtIsoFromZero k v bx by'

#print axioms srcIsoPair
#print axioms tgtIsoPair
end AToricMixedSame419
