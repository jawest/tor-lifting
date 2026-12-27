import AToricWJets419
import AToricHomologyTest419
import Mathlib.CategoryTheory.Comma.Arrow

namespace AToricWideH1419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricAdjacentChain419
open AToricScalar419 AToricTransport419 AToricAdjacentTor419 AToricJetSpecialize419 AToricJetSpecialize419
open AToricHomologyTest419 AToricSymTests419 AToricWJets419
set_option maxHeartbeats 550000
universe u
variable (k : Type u) [Field k]
def par : Bounds := ⟨1,1,1,1,by decide,by decide,by decide,by decide,by decide,by decide⟩

local notation "X₀" => AToricPeriodicExact419.Xc k
local notation "Y₀" => AToricPeriodicExact419.Yc k
local notation "Z₀" => AToricPeriodicExact419.Zc k
local notation "A₀" => Z₀^par.j
local notation "gg" => AToricPeriodicExact419.rel X₀ Y₀ A₀ (Z₀^par.g*A₀)
local notation "π" => fixedMk gg
local notation "J" => AToricJetSpecialize419.D k 6
local notation "τ" => t k 6
local notation "H" => AToricWJets419.geomHyp k par
local notation "P" => srcRes X₀ Y₀ A₀ A₀ (Z₀^par.g) H.1 H.2.1 H.2.2.2
local notation "Q'" => tgtRes X₀ Y₀ A₀ A₀ (Z₀^par.g) H.1 H.2.1 H.2.2.1
local notation "L" => liftInc X₀ Y₀ A₀ A₀ (Z₀^par.g) H.1 H.2.1 H.2.2.1 H.2.2.2
private theorem rxy : (τ^3)*((1+τ)*τ^3)=(τ^2)^3 := by
  have h : τ^3*τ^3=0 := by rw [←pow_add]; exact t_nil k 6
  rw [←pow_mul,t_nil]
  linear_combination (1+τ)*h

noncomputable def jetWide : AToricPeriodicExact419.Q gg →+* J :=
  (coneEval k 3 ((jetMk k 6).comp Polynomial.C) (τ^3) ((1+τ)*τ^3) (τ^2)
    (rxy k)).comp (Ideal.quotEquivOfEq (ideal_agree k par)).toRingHom

theorem jet_wide_mk (q : AToricPeriodicExact419.S k) :
    jetWide k (π q) = eval3 k ((jetMk k 6).comp Polynomial.C) (τ^3) ((1+τ)*τ^3) (τ^2) q := by
  rw [jetWide,RingHom.comp_apply,fixedMk]
  let ev := coneEval k 3 ((jetMk k 6).comp Polynomial.C) (τ^3) ((1+τ)*τ^3) (τ^2) (rxy k)
  exact congrArg ev (Ideal.quotEquivOfEq_mk (ideal_agree k par) q)

noncomputable abbrev scalarFunctor := ModuleCat.extendScalars.{u,u,u} (jetWide k)
local notation "G" => scalarFunctor k
noncomputable abbrev mappedFunctor := (G).mapHomologicalComplex (ComplexShape.down ℕ)
local notation "GG" => mappedFunctor k
local notation "E" => ciso (jetWide k)

noncomputable def V := HomologicalComplex.shortComplexFunctor' (ModuleCat J) (ComplexShape.down ℕ) 2 1 0

noncomputable def S := (V k).obj ((GG).obj (P).complex)
noncomputable def T := (V k).obj ((GG).obj (Q').complex)
noncomputable def F1 : S k ⟶ T k := (V k).map ((GG).map L)

theorem coeffX : jetWide k (π X₀) = τ^3 := by rw [jet_wide_mk]; exact eval3_x k _ _ _ _
theorem coeffY : jetWide k (π Y₀) = (1+τ)*τ^3 := by rw [jet_wide_mk]; exact eval3_y k _ _ _ _
theorem coeffZ : jetWide k (π Z₀) = τ^2 := by rw [jet_wide_mk]; exact eval3_z k _ _ _ _
theorem coeffZZ : jetWide k (π (Z₀^par.g*A₀)) = τ^4 := by
  change jetWide k (π (Z₀^1*Z₀^1))=τ^4
  rw [pow_one,map_mul,map_mul,coeffZ,←pow_add]
theorem coeffA : jetWide k (π A₀) = τ^2 := by
  change jetWide k (π (Z₀^1))=τ^2
  rw [pow_one,coeffZ]

noncomputable def A : F J ⟶ F J := matrix (-τ^4) (-((1+τ)*τ^3)) (τ^3) (τ^2)
noncomputable def B : F J ⟶ F J := matrix (τ^4) ((1+τ)*τ^3) (-τ^3) (-τ^2)
noncomputable def W : F J ⟶ F J := matrix (τ^2) 0 0 1

theorem wireS : (S k).g ≫ (E).hom = (E).hom ≫ A k := by
  change (G).map ((P).complex.d 1 0) ≫ (E).hom = _
  have h : (P).complex.d 1 0 = matrix (-π (Z₀^par.g*A₀)) (-π Y₀) (π X₀) (π A₀) := by
    let e := rel_eq X₀ Y₀ A₀ A₀ (Z₀^par.g)
    have eq := ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q gg))
      (dif (π X₀) (π Y₀) (π (Z₀^par.g*A₀)) (π A₀))
      (dif_square _ _ _ _ (fact gg X₀ Y₀ (Z₀^par.g*A₀) A₀ e)) 0
    exact eq.trans (by simp [dif])
  rw [h,extend_signedOdd,coeffX,coeffY,coeffZZ,coeffA]
  rfl

theorem wireT : (T k).f ≫ (E).hom = (E).hom ≫ B k := by
  change (G).map ((Q').complex.d 2 1) ≫ (E).hom = _
  have h : (Q').complex.d 2 1 = matrix (π (Z₀^par.g*A₀)) (π Y₀) (-π X₀) (-π A₀) := by
    have eq := ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q gg))
      (dif (π X₀) (π Y₀) (π A₀) (π (Z₀^par.g*A₀)))
      (dif_square _ _ _ _ (fact gg X₀ Y₀ A₀ (Z₀^par.g*A₀) rfl)) 1
    exact eq.trans (by simp [dif])
  rw [h,extend_signedEven,coeffX,coeffY,coeffZZ,coeffA]
  rfl

theorem wireW : (F1 k).τ₂ ≫ (E).hom = (E).hom ≫ W k := by
  change (G).map ((L).f 1) ≫ (E).hom = _
  have h := actual_derived_entries X₀ Y₀ A₀ A₀ (Z₀^par.g) (jetWide k) H.1 H.2.1 H.2.2.1 H.2.2.2 1
  have hZ : jetWide k (π (Z₀^par.g))=τ^2 := by
    change jetWide k (π (Z₀^1))=τ^2
    rw [pow_one,coeffZ]
  simpa only [hZ,W,dg,Nat.one_mod,one_ne_zero,if_false] using h

noncomputable def compare1 :
    (HomologicalComplex.homologyFunctor (ModuleCat J) (ComplexShape.down ℕ) 1) ≅
      V k ⋙ ShortComplex.homologyFunctor (ModuleCat J) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq'; rfl) (by simp)

noncomputable def mapOnScaleTor (n : ℕ) :=
  ((G).leftDerived n).map (idealInc X₀ Y₀ A₀ A₀ (Z₀^par.g))

theorem intrinsic (l : ℕ) :
    kills (τ^l) (mapOnScaleTor k 1) ↔ kills (τ^l) (ShortComplex.homologyMap (F1 k)) := by
  have A₁ := kills_congr
    ((P).isoLeftDerivedObj G 1) ((Q').isoLeftDerivedObj G 1) (τ^l) (mapOnScaleTor k 1)
    ((GG ⋙ HomologicalComplex.homologyFunctor _ _ 1).map L) (actual_derived_comm X₀ Y₀ A₀ A₀ (Z₀^par.g) (jetWide k) H.1 H.2.1 H.2.2.1 H.2.2.2 1)
  have A₂ := kills_congr ((compare1 k).app ((GG).obj (P).complex))
    ((compare1 k).app ((GG).obj (Q').complex)) (τ^l)
    ((GG ⋙ HomologicalComplex.homologyFunctor _ _ 1).map L)
    (ShortComplex.homologyMap (F1 k)) ((compare1 k).hom.naturality ((GG).map L))
  exact A₁.trans A₂

#print axioms wireS
#print axioms wireT
#print axioms wireW
#print axioms intrinsic
end AToricWideH1419
