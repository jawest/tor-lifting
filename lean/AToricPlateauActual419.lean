import AToricPlateauH1419
import AToricPlateauCriterion419

namespace AToricPlateauActual419
open CategoryTheory CategoryTheory.Limits
open AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricScalar419 AToricTransport419
open AToricAdjacentTor419 AToricAdjacentChain419 AToricJetSpecialize419 AToricSymTests419
open AToricHomologyTest419 AToricPlateauJets419 AToricPlateauH1419 AToricPlateauCriterion419
universe u
variable (k : Type u) [Field k] (p : Bounds) (e : ℕ) (he : e≤p.b)
local notation "X₀" => AToricPeriodicExact419.Xc k
local notation "Y₀" => AToricPeriodicExact419.Yc k
local notation "Z₀" => AToricPeriodicExact419.Zc k
local notation "A₀" => Z₀^p.j
local notation "gg" => AToricPeriodicExact419.rel X₀ Y₀ A₀ (Z₀^p.g*A₀)
local notation "J" => AToricJetSpecialize419.D k (p.b+e)
local notation "τ" => t k (p.b+e)
local notation "H" => AToricPlateauJets419.geomHyp k p
local notation "P" => srcRes X₀ Y₀ A₀ A₀ (Z₀^p.g) H.1 H.2.1 H.2.2.2
variable (U V : AToricJetSpecialize419.D k (p.b+e))
local notation "A₁" => AToricPlateauRing419.source k (p.b+e) p.a p.s U V
local notation "BS₁" => AToricPlateauRing419.sourceBoundary k (p.b+e) p.a p.s U V
local notation "BT₁" => AToricPlateauRing419.targetBoundary k (p.b+e) p.a p.s U V
local notation "E" => ciso (jet k p e he U V)

private theorem eval_A (v : J × J) : A k p e U V v=A₁ v := by
  apply Prod.ext
  · change (-τ^(p.a+2*p.s))*v.1+(-(V*τ^p.b))*v.2 =
      -τ^(p.a+2*p.s)*v.1-V*τ^(p.a+p.s)*v.2
    unfold Bounds.b
    ring
  · rfl
private theorem eval_BS (v : J × J) : BS k p e U V v=BS₁ v := by
  apply Prod.ext
  · rfl
  · change (-(U*τ^p.b))*v.1+(-τ^(p.a+2*p.s))*v.2 =
      -U*τ^(p.a+p.s)*v.1-τ^(p.a+2*p.s)*v.2
    unfold Bounds.b
    ring
private theorem eval_BT (v : J × J) : B k p e U V v=BT₁ v := by
  apply Prod.ext
  · rfl
  · change (-(U*τ^p.b))*v.1+(-τ^p.a)*v.2 =
      -U*τ^(p.a+p.s)*v.1-τ^p.a*v.2
    unfold Bounds.b
    ring
private theorem eval_W (v : J × J) (l : ℕ) :
    τ^l • W k p e v = scaledArrow k (p.b+e) p.s v l := by
  apply Prod.ext
  · change τ^l*(τ^p.h*v.1+0*v.2)=τ^l*(τ^(2*p.s)*v.1)
    rw [h_eq]
    ring
  · change τ^l*(0*v.1+1*v.2)=τ^l*v.2
    ring

noncomputable abbrev sourceTor :=
  ((scalarFunctor k p e he U V).leftDerived 1).obj (ModuleCat.of _ (FI gg X₀ (Z₀^p.g*A₀)))

noncomputable def endpointIso :
    sourceTor k p e he U V ≅ (S k p e he U V).homology :=
  (P).isoLeftDerivedObj (scalarFunctor k p e he U V) 1 ≪≫
    (compare1 k p e).app ((mappedFunctor k p e he U V).obj (P).complex)

theorem endpoint_equiv (l : ℕ) :
    kills (τ^l) (𝟙 (sourceTor k p e he U V)) ↔ endpointKilled k (p.b+e) p.a p.s U V l := by
  let I := endpointIso k p e he U V
  have hh := kills_congr I I (τ^l) (𝟙 _) (𝟙 _) (by simp)
  refine hh.trans ?_
  have h := kills_coordinates (𝟙 (S k p e he U V)) (τ^l) E E E E
    (A k p e U V) (BS k p e U V) (𝟙 (F J)) (wireS k p e he U V)
    (wireBS k p e he U V) (by change 𝟙 _ ≫ _ = _ ≫ 𝟙 _; simp)
  rw [show ShortComplex.homologyMap (𝟙 (S k p e he U V)) = 𝟙 _ from
    (ShortComplex.homologyFunctor _).map_id _] at h
  refine h.trans ?_
  unfold endpointKilled
  constructor <;> intro hh v hv
  · obtain ⟨q,hq⟩ := hh v (by rw [eval_A]; exact hv)
    refine ⟨q,?_⟩
    rw [eval_BS] at hq
    simpa only [ModuleCat.id_apply,scale] using hq
  · obtain ⟨q,hq⟩ := hh v (by rw [← eval_A]; exact hv)
    refine ⟨q,?_⟩
    rw [eval_BS]
    simpa only [ModuleCat.id_apply,scale] using hq

theorem arrow_equiv (l : ℕ) :
    kills (τ^l) (mapOnScaleTor k p e he U V 1) ↔ arrowKilled k (p.b+e) p.a p.s U V l := by
  rw [intrinsic]
  refine (kills_coordinates (F1 k p e he U V) (τ^l) E E E E
    (A k p e U V) (B k p e U V) (W k p e)
    (wireS k p e he U V) (wireT k p e he U V) (wireW k p e he U V)).trans ?_
  unfold arrowKilled
  constructor
  · intro f v hv
    obtain ⟨q,hq⟩ := f v ((eval_A k p e U V v).trans hv)
    exact ⟨q,(eval_BT k p e U V q).symm.trans (hq.trans (eval_W k p e v l))⟩
  · intro f v hv
    obtain ⟨q,hq⟩ := f v ((eval_A k p e U V v).symm.trans hv)
    exact ⟨q,(eval_BT k p e U V q).trans (hq.trans (eval_W k p e v l).symm)⟩

theorem endpoint_threshold (β : ℕ) (C : (AToricJetSpecialize419.D k (p.b+e))ˣ)
    (hβ : β≤p.b+e) (hD : τ^(p.a+2*p.s)*(U*V-1)=τ^β*(Units.val C)) (l : ℕ) :
    kills (τ^l) (𝟙 (sourceTor k p e he U V)) ↔ p.a-((p.b+e)-β)≤l :=
  (endpoint_equiv k p e he U V l).trans
    (endpoint_exponent k (p.b+e) p.a p.s β U V C (by unfold Bounds.b; omega) hβ hD l)

theorem combined_defect (β : ℕ) (C : (AToricJetSpecialize419.D k (p.b+e))ˣ)
    (hβ : β≤p.b+e) (hD : τ^(p.a+2*p.s)*(U*V-1)=τ^β*(Units.val C)) :
    (¬kills (τ^(p.a-1)) (𝟙 (sourceTor k p e he U V)) ∧
      kills (τ^p.r) (mapOnScaleTor k p e he U V 1)) ↔ τ^e ∣ U*V-1 := by
  rw [endpoint_equiv,arrow_equiv]
  exact combined_detector k (p.b+e) p.a p.s β U V C e rfl
    (lt_of_lt_of_le (Nat.mul_pos p.hd p.hg) (a_bound p)) (a_bound p) hβ hD

#print axioms endpoint_threshold
#print axioms endpointIso
#print axioms endpoint_equiv
#print axioms arrow_equiv
#print axioms combined_defect
end AToricPlateauActual419
