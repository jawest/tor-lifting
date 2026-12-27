import AToricWTor419
import AToricImbH1419
import AToricImbShear419

namespace AToricImbSame419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricScalar419 AToricTransport419
open AToricAdjacentTor419 AToricAdjacentChain419 AToricJetSpecialize419 AToricJetSpecialize419
open AToricImbH1419 AToricImbShear419 AToricImbJets419 AToricSymTests419 AToricWTor419
universe u
variable (k : Type u) [Field k] (v : Bounds)
variable (l : ℕ) (hl : l ≤ v.e)
local notation "X₀" => AToricPeriodicExact419.Xc k
local notation "Y₀" => AToricPeriodicExact419.Yc k
local notation "Z₀" => AToricPeriodicExact419.Zc k
local notation "A₀" => Z₀^v.j
local notation "gg" => AToricPeriodicExact419.rel X₀ Y₀ A₀ (Z₀^v.g*A₀)
local notation "J" => AToricSymTests419.J v k
local notation "τ" => t k v.n
local notation "π" => fixedMk gg
local notation "H" => AToricImbJets419.geomHyp k v
local notation "P" => srcRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.2
local notation "Q'" => tgtRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.1
local notation "C₀" => AToricPeriodicExact419.Q gg
variable (cx cy : AToricJetSpecialize419.D k v.n) (w : (AToricSymTests419.J v k)ˣ)
local notation "ζ" => (Units.val w)
local notation "σ" => (Units.val ((w^v.j)⁻¹))
local notation "z₀" => τ^v.a*ζ^v.j
local notation "r₀" => τ^(v.s-l)
local notation "cx₀" => cx*σ*τ^(2*l)
local notation "cy₀" => cy*σ

noncomputable abbrev sd := dif (π X₀) (π Y₀) (π (Z₀^v.g*A₀)) (π A₀)
noncomputable abbrev td := dif (π X₀) (π Y₀) (π A₀) (π (Z₀^v.g*A₀))

theorem sdSq : ∀ n, sd k v (n+1) ≫ sd k v n = 0 :=
  dif_square _ _ _ _ (fact gg X₀ Y₀ (Z₀^v.g*A₀) A₀ (rel_eq X₀ Y₀ A₀ A₀ (Z₀^v.g)))
theorem tdSq : ∀ n, td k v (n+1) ≫ td k v n = 0 :=
  dif_square _ _ _ _ (fact gg X₀ Y₀ A₀ (Z₀^v.g*A₀) rfl)

theorem sd_eq : transported (jet k v l hl cx cy ζ) (sd k v) = diffSource z₀ r₀ cx₀ cy₀ := by
  have hsl : l≤v.s := hl.trans v.hde
  have ha : τ^v.a*τ^(v.s-l)=τ^(v.b-l) := by
    rw [←pow_add]; congr 1; unfold Bounds.b; omega
  have hb : τ^(2*l)*τ^(v.b-l)=τ^(v.b+l) := by
    have hbl : l≤v.b := by unfold Bounds.b; omega
    rw [←pow_add]; congr 1; omega
  have hi := pivot_unit k v w
  have hx : cx₀*(z₀*r₀)=cx*τ^(v.b+l) := by
    calc cx₀*(z₀*r₀)=cx*(σ*ζ^v.j)*(τ^(2*l)*(τ^v.a*τ^(v.s-l))) := by ring
      _=_ := by rw [hi,mul_one,ha,hb]
  have hy : cy₀*(z₀*r₀)=cy*τ^(v.b-l) := by
    calc cy₀*(z₀*r₀)=cy*(σ*ζ^v.j)*(τ^v.a*τ^(v.s-l)) := by ring
      _=_ := by rw [hi,mul_one,ha]
  funext n
  by_cases hn : n%2=0
  · have e : sd k v n = matrix (-π (Z₀^v.g*A₀)) (-π Y₀) (π X₀) (π A₀) := by simp [sd,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffSource,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hx,hy]
  · have e : sd k v n = matrix (π A₀) (π Y₀) (-π X₀) (-π (Z₀^v.g*A₀)) := by simp [sd,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffSource,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hx,hy]

theorem td_eq : transported (jet k v l hl cx cy ζ) (td k v) = diffTarget z₀ r₀ cx₀ cy₀ := by
  have hsl : l≤v.s := hl.trans v.hde
  have ha : τ^v.a*τ^(v.s-l)=τ^(v.b-l) := by
    rw [←pow_add]; congr 1; unfold Bounds.b; omega
  have hb : τ^(2*l)*τ^(v.b-l)=τ^(v.b+l) := by
    have hbl : l≤v.b := by unfold Bounds.b; omega
    rw [←pow_add]; congr 1; omega
  have hi := pivot_unit k v w
  have hx : cx₀*(z₀*r₀)=cx*τ^(v.b+l) := by
    calc cx₀*(z₀*r₀)=cx*(σ*ζ^v.j)*(τ^(2*l)*(τ^v.a*τ^(v.s-l))) := by ring
      _=_ := by rw [hi,mul_one,ha,hb]
  have hy : cy₀*(z₀*r₀)=cy*τ^(v.b-l) := by
    calc cy₀*(z₀*r₀)=cy*(σ*ζ^v.j)*(τ^v.a*τ^(v.s-l)) := by ring
      _=_ := by rw [hi,mul_one,ha]
  funext n
  by_cases hn : n%2=0
  · have e : td k v n = matrix (-π A₀) (-π Y₀) (π X₀) (π (Z₀^v.g*A₀)) := by simp [td,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffTarget,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hx,hy]
  · have e : td k v n = matrix (π (Z₀^v.g*A₀)) (π Y₀) (-π X₀) (-π A₀) := by simp [td,dif,hn]
    rw [transported_matrix _ _ _ _ _ _ _ e]
    simp only [diffTarget,hn,if_true,if_false,map_neg,neg_zero,coeffX,coeffY,coeffZZ,coeffA,hx,hy]

include hl in
theorem sdJSq (n : ℕ) : diffSource z₀ r₀ cx₀ cy₀ (n+1) ≫ diffSource z₀ r₀ cx₀ cy₀ n = 0 := by
  rw [← sd_eq]
  exact transport_square (jet k v l hl cx cy ζ) (sd k v) (sdSq k v) n
include hl in
theorem tdJSq (n : ℕ) : diffTarget z₀ r₀ cx₀ cy₀ (n+1) ≫ diffTarget z₀ r₀ cx₀ cy₀ n = 0 := by
  rw [← td_eq]
  exact transport_square (jet k v l hl cx cy ζ) (td k v) (tdSq k v) n

private theorem chain_eq {d e : ℕ → (F J ⟶ F J)} (h : d=e)
    (sq : ∀ n, d (n+1) ≫ d n = 0) (sq' : ∀ n, e (n+1) ≫ e n = 0) :
    ChainComplex.of (fun _ : ℕ => F J) d sq = ChainComplex.of (fun _ : ℕ => F J) e sq' := by
  subst e
  rfl


include hl in
private theorem shear_nil : cx₀*cy₀*z₀*r₀*r₀=0 := by
  have hsl : l≤v.s := hl.trans v.hde
  have hpow : τ^(2*l)*τ^v.a*τ^(v.s-l)*τ^(v.s-l)=0 := by
    rw [←pow_add,←pow_add,←pow_add,t_power_zero]
    have hh : v.e≤v.s := v.hde
    unfold Bounds.n Bounds.b
    omega
  linear_combination cx*cy*σ^2*ζ^v.j*hpow

noncomputable def srcIsoFromZero :
    (mappedFunctor k v l hl 0 0 ζ).obj (P).complex ≅ (mappedFunctor k v l hl cx cy ζ).obj (P).complex :=
  complexComparison (jet k v l hl 0 0 ζ) (sd k v) (sdSq k v) ≪≫
    eqToIso (chain_eq k v (by simpa only [zero_mul] using sd_eq k v l hl 0 0 w) _ (by simpa only [zero_mul] using sdJSq k v l hl 0 0 w)) ≪≫
    srcIso z₀ r₀ cx₀ cy₀ (by simpa only [zero_mul] using sdJSq k v l hl 0 0 w) (sdJSq k v l hl cx cy w)
      (shear_nil k v l hl cx cy w) ≪≫
    (eqToIso (chain_eq k v (sd_eq k v l hl cx cy w) _ (sdJSq k v l hl cx cy w))).symm ≪≫
    (complexComparison (jet k v l hl cx cy ζ) (sd k v) (sdSq k v)).symm

noncomputable def tgtIsoFromZero :
    (mappedFunctor k v l hl 0 0 ζ).obj (Q').complex ≅ (mappedFunctor k v l hl cx cy ζ).obj (Q').complex :=
  complexComparison (jet k v l hl 0 0 ζ) (td k v) (tdSq k v) ≪≫
    eqToIso (chain_eq k v (by simpa only [zero_mul] using td_eq k v l hl 0 0 w) _ (by simpa only [zero_mul] using tdJSq k v l hl 0 0 w)) ≪≫
    tgtIso z₀ r₀ cx₀ cy₀ (by simpa only [zero_mul] using tdJSq k v l hl 0 0 w) (tdJSq k v l hl cx cy w)
      (shear_nil k v l hl cx cy w) ≪≫
    (eqToIso (chain_eq k v (td_eq k v l hl cx cy w) _ (tdJSq k v l hl cx cy w))).symm ≪≫
    (complexComparison (jet k v l hl cx cy ζ) (td k v) (tdSq k v)).symm

noncomputable def srcIsoPair (ax ay bx by' : J) :
    (mappedFunctor k v l hl ax ay ζ).obj (P).complex ≅ (mappedFunctor k v l hl bx by' ζ).obj (P).complex :=
  (srcIsoFromZero k v l hl ax ay w).symm ≪≫ srcIsoFromZero k v l hl bx by' w

noncomputable def tgtIsoPair (ax ay bx by' : J) :
    (mappedFunctor k v l hl ax ay ζ).obj (Q').complex ≅ (mappedFunctor k v l hl bx by' ζ).obj (Q').complex :=
  (tgtIsoFromZero k v l hl ax ay w).symm ≪≫ tgtIsoFromZero k v l hl bx by' w

#print axioms srcIsoPair
#print axioms tgtIsoPair
end AToricImbSame419
