import AToricImbJets419
import AToricHomologyTest419
import Mathlib.CategoryTheory.Comma.Arrow

namespace AToricImbH1419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricAdjacentChain419
open AToricScalar419 AToricTransport419 AToricAdjacentTor419 AToricJetSpecialize419 AToricJetSpecialize419
open AToricHomologyTest419 AToricSymTests419 AToricImbJets419
set_option maxHeartbeats 550000
universe u
variable (k : Type u) [Field k] (v : Bounds)
variable (l : ℕ) (hl : l ≤ v.e)
local notation "X₀" => AToricPeriodicExact419.Xc k
local notation "Y₀" => AToricPeriodicExact419.Yc k
local notation "Z₀" => AToricPeriodicExact419.Zc k
local notation "A₀" => Z₀^v.j
local notation "gg" => AToricPeriodicExact419.rel X₀ Y₀ A₀ (Z₀^v.g*A₀)
local notation "π" => fixedMk gg
local notation "J" => AToricSymTests419.J v k
local notation "τ" => t k v.n
local notation "H" => AToricImbJets419.geomHyp k v
local notation "P" => srcRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.2
local notation "Q'" => tgtRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.1
local notation "L" => liftInc X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.1 H.2.2.2
variable (cx cy w : AToricJetSpecialize419.D k v.n)
noncomputable abbrev scalarFunctor := ModuleCat.extendScalars.{u,u,u} (jet k v l hl cx cy w)
local notation "G" => scalarFunctor k v l hl cx cy w
noncomputable abbrev mappedFunctor := (G).mapHomologicalComplex (ComplexShape.down ℕ)
local notation "GG" => mappedFunctor k v l hl cx cy w
local notation "E" => ciso (jet k v l hl cx cy w)

noncomputable def V := HomologicalComplex.shortComplexFunctor' (ModuleCat J) (ComplexShape.down ℕ) 2 1 0

noncomputable def S := (V k v).obj ((GG).obj (P).complex)
noncomputable def T := (V k v).obj ((GG).obj (Q').complex)
noncomputable def F1 : S k v l hl cx cy w ⟶ T k v l hl cx cy w := (V k v).map ((GG).map L)

theorem coeffX : jet k v l hl cx cy w (π X₀) = cx*τ^(v.b+l) := jet_x k v l hl cx cy w
theorem coeffY : jet k v l hl cx cy w (π Y₀) = cy*τ^(v.b-l) := jet_y k v l hl cx cy w
theorem coeffZZ : jet k v l hl cx cy w (π (Z₀^v.g*A₀)) = 0 := jet_za k v l hl cx cy w
theorem coeffA : jet k v l hl cx cy w (π A₀) = τ^v.a*w^v.j := jet_a k v l hl cx cy w

noncomputable def A : F J ⟶ F J := matrix 0 (-(cy*τ^(v.b-l))) (cx*τ^(v.b+l)) (τ^v.a*w^v.j)
noncomputable def B : F J ⟶ F J := matrix 0 (cy*τ^(v.b-l)) (-(cx*τ^(v.b+l))) (-(τ^v.a*w^v.j))
noncomputable def W : F J ⟶ F J := matrix (τ^v.h*w^v.g) 0 0 1

theorem wireS : (S k v l hl cx cy w).g ≫ (E).hom = (E).hom ≫ A k v l cx cy w := by
  change (G).map ((P).complex.d 1 0) ≫ (E).hom = _
  have h : (P).complex.d 1 0 = matrix (-π (Z₀^v.g*A₀)) (-π Y₀) (π X₀) (π A₀) := by
    let e := rel_eq X₀ Y₀ A₀ A₀ (Z₀^v.g)
    have eq := ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q gg))
      (dif (π X₀) (π Y₀) (π (Z₀^v.g*A₀)) (π A₀))
      (dif_square _ _ _ _ (fact gg X₀ Y₀ (Z₀^v.g*A₀) A₀ e)) 0
    exact eq.trans (by simp [dif])
  rw [h,extend_signedOdd,coeffX,coeffY,coeffZZ,coeffA,neg_zero]
  rfl

theorem wireT : (T k v l hl cx cy w).f ≫ (E).hom = (E).hom ≫ B k v l cx cy w := by
  change (G).map ((Q').complex.d 2 1) ≫ (E).hom = _
  have h : (Q').complex.d 2 1 = matrix (π (Z₀^v.g*A₀)) (π Y₀) (-π X₀) (-π A₀) := by
    have eq := ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q gg))
      (dif (π X₀) (π Y₀) (π A₀) (π (Z₀^v.g*A₀)))
      (dif_square _ _ _ _ (fact gg X₀ Y₀ A₀ (Z₀^v.g*A₀) rfl)) 1
    exact eq.trans (by simp [dif])
  rw [h,extend_signedEven,coeffX,coeffY,coeffZZ,coeffA]
  rfl

theorem wireW : (F1 k v l hl cx cy w).τ₂ ≫ (E).hom = (E).hom ≫ W k v w := by
  change (G).map ((L).f 1) ≫ (E).hom = _
  have h := actual_derived_entries X₀ Y₀ A₀ A₀ (Z₀^v.g) (jet k v l hl cx cy w) H.1 H.2.1 H.2.2.1 H.2.2.2 1
  simpa only [map_pow,jet_z,mul_pow,← pow_mul,Bounds.h,W,dg,Nat.one_mod,one_ne_zero,if_false] using h

noncomputable def compare1 :
    (HomologicalComplex.homologyFunctor (ModuleCat J) (ComplexShape.down ℕ) 1) ≅
      V k v ⋙ ShortComplex.homologyFunctor (ModuleCat J) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq'; rfl) (by simp)

noncomputable def mapOnScaleTor (n : ℕ) :=
  ((G).leftDerived n).map (idealInc X₀ Y₀ A₀ A₀ (Z₀^v.g))

theorem intrinsic (d : ℕ) :
    kills (τ^d) (mapOnScaleTor k v l hl cx cy w 1) ↔ kills (τ^d) (ShortComplex.homologyMap (F1 k v l hl cx cy w)) := by
  have A₁ := kills_congr
    ((P).isoLeftDerivedObj G 1) ((Q').isoLeftDerivedObj G 1) (τ^d) (mapOnScaleTor k v l hl cx cy w 1)
    ((GG ⋙ HomologicalComplex.homologyFunctor _ _ 1).map L) (actual_derived_comm X₀ Y₀ A₀ A₀ (Z₀^v.g) (jet k v l hl cx cy w) H.1 H.2.1 H.2.2.1 H.2.2.2 1)
  have A₂ := kills_congr ((compare1 k v).app ((GG).obj (P).complex))
    ((compare1 k v).app ((GG).obj (Q').complex)) (τ^d)
    ((GG ⋙ HomologicalComplex.homologyFunctor _ _ 1).map L)
    (ShortComplex.homologyMap (F1 k v l hl cx cy w)) ((compare1 k v).hom.naturality ((GG).map L))
  exact A₁.trans A₂

#print axioms wireS
#print axioms wireT
#print axioms wireW
#print axioms intrinsic
end AToricImbH1419
