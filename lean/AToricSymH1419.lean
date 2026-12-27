import AToricSymJets419
import AToricHomologyTest419
import Mathlib.CategoryTheory.Comma.Arrow

namespace AToricSymH1419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricAdjacentChain419
open AToricScalar419 AToricTransport419 AToricAdjacentTor419 AToricJetSpecialize419 AToricJetSpecialize419
open AToricHomologyTest419 AToricSymTests419 AToricSymJets419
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
local notation "H" => AToricSymJets419.geomHyp k v
local notation "P" => srcRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.2
local notation "Q'" => tgtRes X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.1
local notation "L" => liftInc X₀ Y₀ A₀ A₀ (Z₀^v.g) H.1 H.2.1 H.2.2.1 H.2.2.2
variable (c : AToricJetSpecialize419.D k v.n)
noncomputable abbrev scalarFunctor := ModuleCat.extendScalars.{u,u,u} (jet k v c)
local notation "G" => scalarFunctor k v c
noncomputable abbrev mappedFunctor := (G).mapHomologicalComplex (ComplexShape.down ℕ)
local notation "GG" => mappedFunctor k v c
local notation "E" => ciso (jet k v c)

noncomputable def V := HomologicalComplex.shortComplexFunctor' (ModuleCat J) (ComplexShape.down ℕ) 2 1 0

noncomputable def S := (V k v).obj ((GG).obj (P).complex)
noncomputable def T := (V k v).obj ((GG).obj (Q').complex)
noncomputable def F1 : S k v c ⟶ T k v c := (V k v).map ((GG).map L)

theorem coeffX : jet k v c (π X₀) = c*τ^v.b := jet_x k v c
theorem coeffY : jet k v c (π Y₀) = c*τ^v.b := jet_y k v c
theorem coeffZZ : jet k v c (π (Z₀^v.g*A₀)) = 0 := jet_za k v c
theorem coeffA : jet k v c (π A₀) = τ^v.a := jet_a k v c

noncomputable def A : F J ⟶ F J := matrix 0 (-(c*τ^v.b)) (c*τ^v.b) (τ^v.a)
noncomputable def B : F J ⟶ F J := matrix 0 (c*τ^v.b) (-(c*τ^v.b)) (-τ^v.a)
noncomputable def W : F J ⟶ F J := matrix (τ^v.h) 0 0 1

theorem wireS : (S k v c).g ≫ (E).hom = (E).hom ≫ A k v c := by
  change (G).map ((P).complex.d 1 0) ≫ (E).hom = _
  have h : (P).complex.d 1 0 = matrix (-π (Z₀^v.g*A₀)) (-π Y₀) (π X₀) (π A₀) := by
    let e := rel_eq X₀ Y₀ A₀ A₀ (Z₀^v.g)
    have eq := ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q gg))
      (dif (π X₀) (π Y₀) (π (Z₀^v.g*A₀)) (π A₀))
      (dif_square _ _ _ _ (fact gg X₀ Y₀ (Z₀^v.g*A₀) A₀ e)) 0
    exact eq.trans (by simp [dif])
  rw [h,extend_signedOdd,coeffX,coeffY,coeffZZ,coeffA,neg_zero]
  rfl

theorem wireT : (T k v c).f ≫ (E).hom = (E).hom ≫ B k v c := by
  change (G).map ((Q').complex.d 2 1) ≫ (E).hom = _
  have h : (Q').complex.d 2 1 = matrix (π (Z₀^v.g*A₀)) (π Y₀) (-π X₀) (-π A₀) := by
    have eq := ChainComplex.of_d (fun _ => F (AToricPeriodicExact419.Q gg))
      (dif (π X₀) (π Y₀) (π A₀) (π (Z₀^v.g*A₀)))
      (dif_square _ _ _ _ (fact gg X₀ Y₀ A₀ (Z₀^v.g*A₀) rfl)) 1
    exact eq.trans (by simp [dif])
  rw [h,extend_signedEven,coeffX,coeffY,coeffZZ,coeffA]
  rfl

theorem wireW : (F1 k v c).τ₂ ≫ (E).hom = (E).hom ≫ W k v := by
  change (G).map ((L).f 1) ≫ (E).hom = _
  have h := actual_derived_entries X₀ Y₀ A₀ A₀ (Z₀^v.g) (jet k v c) H.1 H.2.1 H.2.2.1 H.2.2.2 1
  simpa only [map_pow,jet_z,← pow_mul,Bounds.h,W,dg,Nat.one_mod,one_ne_zero,if_false] using h

theorem concreteControls :
    ¬ kills (τ^v.r) (ShortComplex.homologyMap (F1 k v 0)) ∧
      kills (τ^v.r) (ShortComplex.homologyMap (F1 k v 1)) := by
  constructor
  · intro h
    have hc := (kills_coordinates (F1 k v 0) (τ^v.r)
      (ciso (jet k v 0)) (ciso (jet k v 0))
      (ciso (jet k v 0)) (ciso (jet k v 0))
      (A k v 0) (B k v 0) (W k v) (wireS k v 0) (wireT k v 0) (wireW k v 0)).mp h
    have hh : A k v 0 ((1 : J),0) = 0 := by simp [A,matrix]
    obtain ⟨⟨a,b⟩,hab⟩ := hc ((1 : J),0) hh
    apply nonboundary_zero v k b
    have hw : τ^v.r • W k v ((1 : J),0) = (τ^v.b,(0 : J)) := by
      apply Prod.ext
      · change τ^v.r*(τ^v.h*1+0*0)=τ^v.b
        rw [mul_one,mul_zero,add_zero,← pow_add,r_plus_q]
      · simp [W,matrix]
    rw [hw] at hab
    simpa [B,matrix,neg_mul] using hab.symm
  · apply (kills_coordinates (F1 k v 1) (τ^v.r)
      (ciso (jet k v 1)) (ciso (jet k v 1))
      (ciso (jet k v 1)) (ciso (jet k v 1))
      (A k v 1) (B k v 1) (W k v) (wireS k v 1) (wireT k v 1) (wireW k v 1)).mpr
    intro p hp
    have h0 : τ^v.b*p.1 + τ^v.a*p.2 = 0 := by
      have e := congrArg Prod.snd hp
      simpa [A,matrix] using e
    obtain ⟨b,hb⟩ := unit_image v k p.1 p.2 h0
    refine ⟨(0,b),?_⟩
    simpa [B,W,matrix,smul_eq_mul,neg_mul] using hb.symm

noncomputable def compare1 :
    (HomologicalComplex.homologyFunctor (ModuleCat J) (ComplexShape.down ℕ) 1) ≅
      V k v ⋙ ShortComplex.homologyFunctor (ModuleCat J) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq'; rfl) (by simp)

noncomputable def mapOnScaleTor (n : ℕ) :=
  ((G).leftDerived n).map (idealInc X₀ Y₀ A₀ A₀ (Z₀^v.g))

theorem intrinsic (l : ℕ) :
    kills (τ^l) (mapOnScaleTor k v c 1) ↔ kills (τ^l) (ShortComplex.homologyMap (F1 k v c)) := by
  have A₁ := kills_congr
    ((P).isoLeftDerivedObj G 1) ((Q').isoLeftDerivedObj G 1) (τ^l) (mapOnScaleTor k v c 1)
    ((GG ⋙ HomologicalComplex.homologyFunctor _ _ 1).map L) (actual_derived_comm X₀ Y₀ A₀ A₀ (Z₀^v.g) (jet k v c) H.1 H.2.1 H.2.2.1 H.2.2.2 1)
  have A₂ := kills_congr ((compare1 k v).app ((GG).obj (P).complex))
    ((compare1 k v).app ((GG).obj (Q').complex)) (τ^l)
    ((GG ⋙ HomologicalComplex.homologyFunctor _ _ 1).map L)
    (ShortComplex.homologyMap (F1 k v c)) ((compare1 k v).hom.naturality ((GG).map L))
  exact A₁.trans A₂

theorem tor_distinguishes :
    ¬ kills (τ^v.r) (mapOnScaleTor k v 0 1) ∧ kills (τ^v.r) (mapOnScaleTor k v 1 1) :=
  ⟨fun h => (concreteControls k v).1 ((intrinsic k v 0 v.r).mp h),
    (intrinsic k v 1 v.r).mpr (concreteControls k v).2⟩

theorem tor_arrows_noniso :
    IsEmpty (Arrow.mk (mapOnScaleTor k v 0 1) ≅ Arrow.mk (mapOnScaleTor k v 1 1)) := by
  refine ⟨fun e => ?_⟩
  have h := kills_congr ((Arrow.leftFunc : Arrow (ModuleCat J) ⥤ ModuleCat J).mapIso e)
    ((Arrow.rightFunc : Arrow (ModuleCat J) ⥤ ModuleCat J).mapIso e) (τ^v.r)
    (mapOnScaleTor k v 0 1) (mapOnScaleTor k v 1 1) e.hom.w.symm
  exact (tor_distinguishes k v).1 (h.mpr (tor_distinguishes k v).2)

#print axioms tor_arrows_noniso

#print axioms wireS
#print axioms wireT
#print axioms wireW
#print axioms concreteControls
#print axioms intrinsic
#print axioms tor_distinguishes
end AToricSymH1419
