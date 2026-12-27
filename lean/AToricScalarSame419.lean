import AToricScalarTor419
import AToricScalarArc419

namespace AToricScalarSame419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricScalar419 AToricTransport419
open AToricAdjacentTor419 AToricAdjacentChain419 AToricJetSpecialize419
open AToricHomologyTest419 AToricSymH1419 AToricShears419 AToricSymJets419 AToricSymTests419
open AToricSymSame419 AToricScalarTor419 AToricScalarArc419 AToricSymFormalArc419
set_option maxHeartbeats 850000
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "X₀" => AToricPeriodicExact419.Xc k
local notation "Y₀" => AToricPeriodicExact419.Yc k
local notation "Z₀" => AToricPeriodicExact419.Zc k
local notation "A₀" => Z₀^p.j
local notation "gg" => AToricPeriodicExact419.rel X₀ Y₀ A₀ (Z₀^p.g*A₀)
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n
local notation "H" => AToricSymJets419.geomHyp k p
local notation "P" => srcRes X₀ Y₀ A₀ A₀ (Z₀^p.g) H.1 H.2.1 H.2.2.2
local notation "Q'" => tgtRes X₀ Y₀ A₀ A₀ (Z₀^p.g) H.1 H.2.1 H.2.2.1
local notation "κ" => scalar k p

private theorem chainEq {d e : ℕ → (F J ⟶ F J)} (h : d=e)
    (sq : ∀ n, d (n+1) ≫ d n = 0) (sq' : ∀ n, e (n+1) ≫ e n = 0) :
    ChainComplex.of (fun _ : ℕ => F J) d sq = ChainComplex.of (fun _ : ℕ => F J) e sq' := by
  subst e
  rfl

local notation "z" => τ^p.a
local notation "r" => τ^p.s

private theorem src₀ (c : AToricJetSpecialize419.D k p.n) : diffSource z r 0 = diffSource z (c*r) 0 := by
  funext n
  simp [diffSource]
private theorem src₁ (c : AToricJetSpecialize419.D k p.n) : diffSource z r c = diffSource z (c*r) 1 := by
  funext n
  simp [diffSource,(mul_left_comm c z r)]
private theorem tgt₀ (c : AToricJetSpecialize419.D k p.n) : diffTarget z r 0 = diffTarget z (c*r) 0 := by
  funext n
  simp [diffTarget]
private theorem tgt₁ (c : AToricJetSpecialize419.D k p.n) : diffTarget z r c = diffTarget z (c*r) 1 := by
  funext n
  simp [diffTarget,(mul_left_comm c z r)]

private theorem srcSq₀ (c : AToricJetSpecialize419.D k p.n) (n : ℕ) :
    diffSource z (c*r) 0 (n+1) ≫ diffSource z (c*r) 0 n=0 := by
  rw [← src₀ k p c]
  exact sdJSq k p 0 n
private theorem srcSq₁ (c : AToricJetSpecialize419.D k p.n) (n : ℕ) :
    diffSource z (c*r) 1 (n+1) ≫ diffSource z (c*r) 1 n=0 := by
  rw [← src₁ k p c]
  exact sdJSq k p c n
private theorem tgtSq₀ (c : AToricJetSpecialize419.D k p.n) (n : ℕ) :
    diffTarget z (c*r) 0 (n+1) ≫ diffTarget z (c*r) 0 n=0 := by
  rw [← tgt₀ k p c]
  exact tdJSq k p 0 n
private theorem tgtSq₁ (c : AToricJetSpecialize419.D k p.n) (n : ℕ) :
    diffTarget z (c*r) 1 (n+1) ≫ diffTarget z (c*r) 1 n=0 := by
  rw [← tgt₁ k p c]
  exact tdJSq k p c n

private theorem scaled_shear (c : AToricJetSpecialize419.D k p.n) : z*(c*r)*(c*r)=0 := by
  have h : z*r*r=0 := by
    rw [← pow_add,← pow_add]
    exact power_zero p k _ (shear_bound p)
  linear_combination c^2*h

noncomputable def srcToScalar (c : AToricJetSpecialize419.D k p.n) :
    (mappedFunctor k p 0).obj (P).complex ≅ (mappedFunctor k p c).obj (P).complex :=
  complexComparison (jet k p 0) (sd k p) (sdSq k p) ≪≫
    eqToIso (chainEq k p ((sd_eq k p 0).trans (src₀ k p c)) _ (srcSq₀ k p c)) ≪≫
    sources_iso z (c*r) (srcSq₀ k p c) (srcSq₁ k p c) (scaled_shear k p c) ≪≫
    (eqToIso (chainEq k p ((sd_eq k p c).trans (src₁ k p c)) _ (srcSq₁ k p c))).symm ≪≫
    (complexComparison (jet k p c) (sd k p) (sdSq k p)).symm

noncomputable def tgtToScalar (c : AToricJetSpecialize419.D k p.n) :
    (mappedFunctor k p 0).obj (Q').complex ≅ (mappedFunctor k p c).obj (Q').complex :=
  complexComparison (jet k p 0) (td k p) (tdSq k p) ≪≫
    eqToIso (chainEq k p ((td_eq k p 0).trans (tgt₀ k p c)) _ (tgtSq₀ k p c)) ≪≫
    targets_iso z (c*r) (tgtSq₀ k p c) (tgtSq₁ k p c) (scaled_shear k p c) ≪≫
    (eqToIso (chainEq k p ((td_eq k p c).trans (tgt₁ k p c)) _ (tgtSq₁ k p c))).symm ≪≫
    (complexComparison (jet k p c) (td k p) (tdSq k p)).symm

noncomputable def srcPair (c₁ c₂ : J) :
    (mappedFunctor k p c₁).obj (P).complex ≅ (mappedFunctor k p c₂).obj (P).complex :=
  (srcToScalar k p c₁).symm ≪≫ srcToScalar k p c₂

noncomputable def tgtPair (c₁ c₂ : J) :
    (mappedFunctor k p c₁).obj (Q').complex ≅ (mappedFunctor k p c₂).obj (Q').complex :=
  (tgtToScalar k p c₁).symm ≪≫ tgtToScalar k p c₂

theorem arrowDistinguishes (c₁ c₂ : k) (h1 : c₁^2=1) (h2 : c₂^2≠1) :
    IsEmpty (Arrow.mk (mapOnScaleTor k p (κ c₁) 1) ≅
      Arrow.mk (mapOnScaleTor k p (κ c₂) 1)) := by
  refine ⟨fun e => ?_⟩
  have h := kills_congr ((Arrow.leftFunc : Arrow (ModuleCat J) ⥤ ModuleCat J).mapIso e)
    ((Arrow.rightFunc : Arrow (ModuleCat J) ⥤ ModuleCat J).mapIso e) (τ^p.r)
    (mapOnScaleTor k p (κ c₁) 1) (mapOnScaleTor k p (κ c₂) 1) e.hom.w.symm
  exact h2 ((scalar_kills_iff k p c₂).mp (h.mp ((scalar_kills_iff k p c₁).mpr h1)))

theorem leading_unit_family (c : k) (hc₀ : c≠0) (hc : c^2≠1) :
    Nonempty ((mappedFunctor k p (κ 1)).obj (P).complex ≅ (mappedFunctor k p (κ c)).obj (P).complex) ∧
    Nonempty ((mappedFunctor k p (κ 1)).obj (Q').complex ≅ (mappedFunctor k p (κ c)).obj (Q').complex) ∧
    IsEmpty (Arrow.mk (mapOnScaleTor k p (κ 1) 1) ≅ Arrow.mk (mapOnScaleTor k p (κ c) 1)) ∧
    (formalArc k p 1 ∧ ¬ formalArc k p c) ∧
    (∀ x : k, x=1 ∨ x=c → coeff k p.n (κ x*τ^p.b) ⟨p.b,b_lt p⟩ ≠ 0 ∧
      ∀ i : Fin p.n, i.val<p.b → coeff k p.n (κ x*τ^p.b) i=0) ∧
    (coeff k p.n (τ^p.q) ⟨p.q,q_lt p⟩=1) :=
  ⟨⟨srcPair k p (κ 1) (κ c)⟩,⟨tgtPair k p (κ 1) (κ c)⟩,
    arrowDistinguishes k p 1 c (by simp) hc,
    ⟨unit_arc k p,fun ha => hc ((scalar_arc_iff k p c).mp ha)⟩,
    fun x h => scalar_xy_order k p x (by rcases h with rfl|rfl; exacts [one_ne_zero,hc₀]),
    by rw [coeff_tpow,if_pos rfl]⟩

#print axioms srcToScalar
#print axioms tgtToScalar
#print axioms arrowDistinguishes
#print axioms leading_unit_family
end AToricScalarSame419
