import AToricMixedJets419
import AToricHomologyTest419
import Mathlib.CategoryTheory.Comma.Arrow

namespace AToricMixedH1419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricAdjacentChain419
open AToricScalar419 AToricTransport419 AToricAdjacentTor419 AToricJetSpecialize419 AToricJetSpecialize419
open AToricHomologyTest419 AToricSymTests419 AToricMixedJets419
set_option maxHeartbeats 550000
universe u
variable (k : Type u) [Field k] (v : Bounds)
local notation "X₀" => AToricPeriodicExact419.Xc k
local notation "Y₀" => AToricPeriodicExact419.Yc k
local notation "Z₀" => AToricPeriodicExact419.Zc k
local notation "A₀" => Z₀^v.j
local notation "gg" => AToricPeriodicExact419.rel X₀ Y₀ A₀ (Z₀^v.g*A₀)
local notation "π" => fixedMk gg
local notation "J" => AToricSymTests419.J v k
local notation "τ" => t k v.n
local notation "H" => AToricMixedJets419.geomHyp k v
local notation "P" => srcRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.2
local notation "Q'" => tgtRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.1
local notation "L" => liftInc X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.1 H.2.2.2
variable (cx cy : AToricJetSpecialize419.D k v.n)
noncomputable abbrev scalarFunctor := ModuleCat.extendScalars.{u,u,u} (jet k v cx cy)
local notation "G" => scalarFunctor k v cx cy
noncomputable abbrev mappedFunctor := (G).mapHomologicalComplex (ComplexShape.down ℕ)
local notation "GG" => mappedFunctor k v cx cy
local notation "E" => ciso (jet k v cx cy)

noncomputable def V := HomologicalComplex.shortComplexFunctor' (ModuleCat J) (ComplexShape.down ℕ) 2 1 0

noncomputable def S := (V k v).obj ((GG).obj (P).complex)
noncomputable def T := (V k v).obj ((GG).obj (Q').complex)
noncomputable def F1 : S k v cx cy ⟶ T k v cx cy := (V k v).map ((GG).map L)

theorem coeffX : jet k v cx cy (π X₀) = cx*τ^v.b := jet_x k v cx cy
theorem coeffY : jet k v cx cy (π Y₀) = cy*τ^v.b := jet_y k v cx cy
theorem coeffZZ : jet k v cx cy (π (Z₀^v.g*A₀)) = 0 := jet_za k v cx cy
theorem coeffA : jet k v cx cy (π A₀) = τ^v.a := jet_a k v cx cy

noncomputable def A : F J ⟶ F J := matrix 0 (-(cy*τ^v.b)) (cx*τ^v.b) (τ^v.a)
noncomputable def B : F J ⟶ F J := matrix 0 (cy*τ^v.b) (-(cx*τ^v.b)) (-τ^v.a)
noncomputable def W : F J ⟶ F J := matrix (τ^v.h) 0 0 1

theorem wireS : (S k v cx cy).g ≫ (E).hom = (E).hom ≫ A k v cx cy := by
  change (G).map ((P).complex.d 1 0) ≫ (E).hom = _
  have h : (P).complex.d 1 0 = matrix (-π (Z₀^v.g*A₀)) (-π Y₀) (π X₀) (π A₀) := by
    let e := rel_eq X₀ Y₀ A₀ A₀ (Z₀^v.g)
    have eq := ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q gg))
      (dif (π X₀) (π Y₀) (π (Z₀^v.g*A₀)) (π A₀))
      (dif_square _ _ _ _ (fact gg X₀ Y₀ (Z₀^v.g*A₀) A₀ e)) 0
    exact eq.trans (by simp [dif])
  rw [h,extend_signedOdd,coeffX,coeffY,coeffZZ,coeffA,neg_zero]
  rfl

theorem wireT : (T k v cx cy).f ≫ (E).hom = (E).hom ≫ B k v cx cy := by
  change (G).map ((Q').complex.d 2 1) ≫ (E).hom = _
  have h : (Q').complex.d 2 1 = matrix (π (Z₀^v.g*A₀)) (π Y₀) (-π X₀) (-π A₀) := by
    have eq := ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q gg))
      (dif (π X₀) (π Y₀) (π A₀) (π (Z₀^v.g*A₀)))
      (dif_square _ _ _ _ (fact gg X₀ Y₀ A₀ (Z₀^v.g*A₀) rfl)) 1
    exact eq.trans (by simp [dif])
  rw [h,extend_signedEven,coeffX,coeffY,coeffZZ,coeffA]
  rfl

theorem wireW : (F1 k v cx cy).τ₂ ≫ (E).hom = (E).hom ≫ W k v := by
  change (G).map ((L).f 1) ≫ (E).hom = _
  have h := actual_derived_entries X₀ Y₀ A₀ A₀ (Z₀^v.g) (jet k v cx cy) H.1 H.2.1 H.2.2.1 H.2.2.2 1
  simpa only [map_pow,jet_z,← pow_mul,Bounds.h,W,dg,Nat.one_mod,one_ne_zero,if_false] using h

noncomputable def compare1 :
    (HomologicalComplex.homologyFunctor (ModuleCat J) (ComplexShape.down ℕ) 1) ≅
      V k v ⋙ ShortComplex.homologyFunctor (ModuleCat J) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq'; rfl) (by simp)

noncomputable def mapOnScaleTor (n : ℕ) :=
  ((G).leftDerived n).map (idealInc X₀ Y₀ A₀ A₀ (Z₀^v.g))

theorem intrinsic (l : ℕ) :
    kills (τ^l) (mapOnScaleTor k v cx cy 1) ↔ kills (τ^l) (ShortComplex.homologyMap (F1 k v cx cy)) := by
  have A₁ := kills_congr
    ((P).isoLeftDerivedObj G 1) ((Q').isoLeftDerivedObj G 1) (τ^l) (mapOnScaleTor k v cx cy 1)
    ((GG ⋙ HomologicalComplex.homologyFunctor _ _ 1).map L) (actual_derived_comm X₀ Y₀ A₀ A₀ (Z₀^v.g) (jet k v cx cy) H.1 H.2.1 H.2.2.1 H.2.2.2 1)
  have A₂ := kills_congr ((compare1 k v).app ((GG).obj (P).complex))
    ((compare1 k v).app ((GG).obj (Q').complex)) (τ^l)
    ((GG ⋙ HomologicalComplex.homologyFunctor _ _ 1).map L)
    (ShortComplex.homologyMap (F1 k v cx cy)) ((compare1 k v).hom.naturality ((GG).map L))
  exact A₁.trans A₂

#print axioms wireS
#print axioms wireT
#print axioms wireW
#print axioms intrinsic
end AToricMixedH1419
