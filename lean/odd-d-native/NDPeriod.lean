import AToricPeriodicBundle419
import AToricTransport419
import AToricHomologyTest419
namespace OddDerived
open CategoryTheory CategoryTheory.Limits
noncomputable section
variable {R : Type} [CommRing R]

structure Period (R : Type) [CommRing R] where
  V : ModuleCat.{0} R
  M : ModuleCat.{0} R
  d : V ⟶ V
  e : V ⟶ V
  aug : V ⟶ M
  pr : Projective V
  de : ∀ v : V, d v = 0 ↔ ∃ w : V, e w = v
  ed : ∀ v : V, e v = 0 ↔ ∃ w : V, d w = v
  ex : ∀ v : V, aug v = 0 ↔ ∃ w : V, d w = v
  onto : Function.Surjective aug

namespace Period
variable (P : Period R)

def diff (i : ℕ) := if i%2=0 then P.d else P.e

theorem square (i : ℕ) : P.diff (i+1) ≫ P.diff i=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  unfold diff
  by_cases h : i%2=0
  · rw [if_pos h,if_neg (by omega)]
    exact (P.de _).mpr ⟨v,rfl⟩
  rw [if_neg h,if_pos (by omega)]
  exact (P.ed _).mpr ⟨v,rfl⟩

def chain := ChainComplex.of (fun _ => P.V) P.diff P.square

theorem positive (n : ℕ) : P.chain.ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by apply ComplexShape.prev_eq';rfl) (by simp)]
  change (ShortComplex.mk (P.chain.d (n+2) (n+1)) (P.chain.d (n+1) n) _).Exact
  have hd (j : ℕ) : P.chain.d (j+1) j=P.diff j := ChainComplex.of_d _ _ _ _
  simp only [hd]
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ v, P.diff n v=0 → ∃ w, P.diff (n+1) w=v
  unfold diff
  by_cases h : n%2=0
  · rw [if_pos h,if_neg (by omega)]
    exact fun v => (P.de v).mp
  rw [if_neg h,if_pos (by omega)]
  exact fun v => (P.ed v).mp

theorem az : P.d ≫ P.aug=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun v => (P.ex _).mpr ⟨v,rfl⟩

def cok : IsColimit (CokernelCofork.ofπ P.aug P.az) := by
  let S := ShortComplex.mk P.d P.aug P.az
  haveI : Epi S.g := (ModuleCat.epi_iff_surjective _).mpr P.onto
  have he : S.Exact := (ShortComplex.moduleCat_exact_iff S).mpr (fun v => (P.ex v).mp)
  exact he.gIsCokernel

def augmentation : P.chain ⟶ (ChainComplex.single₀ (ModuleCat R)).obj P.M :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨P.aug,by
    have hd : P.chain.d 1 0=P.diff 0 := ChainComplex.of_d (fun _ => P.V) P.diff P.square 0
    rw [hd];exact P.az⟩

theorem quasi : QuasiIso P.augmentation := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | succ n =>
    exact (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).mpr
      (P.positive n)
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff]
    let K := P.chain
    let T := (ChainComplex.single₀ (ModuleCat R)).obj (P.M)
    let V := HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.down ℕ) 1 0 0
    let S := V.obj K
    let S' := V.obj T
    let φ : S ⟶ S' := V.map (P.augmentation)
    change ShortComplex.QuasiIso φ
    have hSg : S.g = 0 := by
      change K.d 0 0 = 0
      apply HomologicalComplex.shape
      decide
    have hSf : S.f = P.d := by
      change K.d 1 0 = P.d
      have e := ChainComplex.of_d (fun _ => P.V) P.diff P.square 0
      exact e.trans (by simp [diff])
    have hS'f : S'.f = 0 := by
      change T.d 1 0 = 0
      apply HomologicalComplex.single_obj_d
    have hS'g : S'.g = 0 := by
      change T.d 0 0 = 0
      apply HomologicalComplex.single_obj_d
    have hψ : S.f ≫ P.aug = 0 := hSf ▸ P.az
    let c : CokernelCofork S.f := CokernelCofork.ofπ (P.aug) hψ
    have hc' (f : P.V ⟶ P.V) (e : f = P.d) (h : f ≫ P.aug = 0) :
        IsColimit (CokernelCofork.ofπ (P.aug) h) := by
      subst f
      exact P.cok
    have hc : IsColimit c := hc' S.f hSf hψ
    let h₁ := ShortComplex.RightHomologyData.ofIsColimitCokernelCofork S hSg c hc
    let h₂ := ShortComplex.RightHomologyData.ofZeros S' hS'f hS'g
    rw [ShortComplex.quasiIso_iff_isIso_rightHomologyMap' φ h₁ h₂]
    have hf0 : φ.τ₂ = P.aug := by
      change (P.augmentation).f 0 = _
      simp [augmentation]
    let ψ : ShortComplex.RightHomologyMapData φ h₁ h₂ := {
      φQ := 𝟙 _
      φH := 𝟙 _
      commp := by simpa [h₁,h₂,c] using hf0.symm
      commg' := by simp [h₁,h₂]
      commι := by simp [h₁,h₂] }
    rw [ψ.rightHomologyMap'_eq]
    dsimp [ψ]
    infer_instance


def res : ProjectiveResolution P.M where
  complex := P.chain
  projective := fun _ => P.pr
  «π» := P.augmentation
  quasiIso := P.quasi

structure Map (Q : Period R) where
  a : P.V ⟶ Q.V
  hd : a ≫ Q.d=P.d ≫ a
  he : a ≫ Q.e=P.e ≫ a

namespace Map
variable {P} {Q : Period R} (u : P.Map Q)

def lift : P.chain ⟶ Q.chain :=
  ChainComplex.ofHom _ _ _ _ _ _ (fun _ => u.a) (by
    intro i
    unfold diff
    split
    · exact u.hd
    exact u.he)

theorem comp_zero : P.d ≫ u.a ≫ Q.aug=0 := by
  rw [←Category.assoc,←u.hd,Category.assoc,Q.az,Limits.comp_zero]

def base : P.M ⟶ Q.M := P.cok.desc (CokernelCofork.ofπ (u.a ≫ Q.aug) u.comp_zero)

theorem comm : P.aug ≫ u.base=u.a ≫ Q.aug := by
  exact P.cok.fac (CokernelCofork.ofπ (u.a ≫ Q.aug) u.comp_zero) WalkingParallelPair.one

theorem comm₀ : u.lift.f 0 ≫ Q.res.π.f 0=P.res.π.f 0 ≫ u.base := by
  change u.a ≫ Q.augmentation.f 0=P.augmentation.f 0 ≫ u.base
  simpa [augmentation] using u.comm.symm
end Map
end Period
end
end OddDerived
