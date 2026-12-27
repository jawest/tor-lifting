import DRSegment
import DRNumbers
import DRBase
import Mathlib.Tactic.Ring
set_option maxHeartbeats 1000000
namespace SmithJet
open CategoryTheory PowerSeries SmithJet.Homology
noncomputable section
variable {B : Type} [CommRing B] {N r n : ℕ} {a : ℕ → ℕ} {t : B}

structure ChainRing (t : B) (N : ℕ) : Prop where
  nil : t^N=0
  divide : ∀ {i j : ℕ}, i≤j → j≤N → ∀ v, t^j ∣ t^i*v ↔ t^(j-i) ∣ v
  strict : ∀ {i : ℕ}, t^i=0 ↔ N ≤ i

theorem truncation (k : Type) [Field k] (N : ℕ) : ChainRing (cut N (X:k⟦X⟧)) N := by
  have ht (i : ℕ) : cut N (X:k⟦X⟧)^i=0 ↔ N ≤ i := by
    rw [←map_pow,null_iff,←mul_one ((X:k⟦X⟧)^i),sharp (map_one _)]
  refine ⟨(ht N).mpr le_rfl,?_,fun {i} => ht i⟩
  intro i j ij jn v
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨V,rfl⟩ := (show Function.Surjective (cut (k:=k) N) from Ideal.Quotient.mk_surjective) v
    obtain ⟨W,rfl⟩ := (show Function.Surjective (cut (k:=k) N) from Ideal.Quotient.mk_surjective) w
    have h : X^N ∣ X^i*V-X^j*W := by rw [←null_iff,map_sub,map_mul,map_mul,map_pow,map_pow,hw,sub_self]
    have d : X^j ∣ X^i*V := by
      simpa using dvd_add (dvd_trans (pow_dvd_pow _ jn) h) (dvd_mul_right (X^j) W)
    have eq : (X:k⟦X⟧)^j=X^i*X^(j-i) := by rw [←pow_add,Nat.add_sub_of_le ij]
    rw [eq,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at d
    rw [←map_pow]
    exact map_dvd _ d
  rintro ⟨w,rfl⟩
  exact ⟨w,by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le ij]⟩

abbrev cyc (t : B) (j : ℕ) := B ⧸ (Ideal.span {t^j} : Ideal B)
abbrev Blocks (t : B) (n : ℕ) (f : ℕ → ℕ) := ∀ i : Fin n, cyc t (f i)

def reduce (t : B) (n : ℕ) (f : ℕ → ℕ) : (Fin n → B) →ₗ[B] Blocks t n f :=
  LinearMap.pi fun i => ((Ideal.span {t^(f i)} : Ideal B).mkQ).comp (LinearMap.proj i)

theorem reduce_onto (t : B) (n : ℕ) (f : ℕ → ℕ) : Function.Surjective (reduce t n f) := by
  intro v
  choose w hw using fun (i : Fin n) => (Ideal.span {t^(f i.val)} : Ideal B).mkQ_surjective (v i)
  exact ⟨w,funext hw⟩

theorem reduce_ker (f : ℕ → ℕ) (v : Fin n → B) :
    reduce t n f v=0 ↔ ∀ i, t^f i.val ∣ v i := by
  rw [funext_iff]
  exact forall_congr' fun i => (Submodule.Quotient.mk_eq_zero _).trans Ideal.mem_span_singleton

variable {S : ShortComplex (ModuleCat.{0} B)}
structure Diag (S : ShortComplex (ModuleCat.{0} B)) (t : B) (N r n : ℕ) (a : ℕ → ℕ) where
  coord : S.X₂ ≃ₗ[B] (Fin n → B)
  cycles : ∀ v, S.g v=0 ↔ ∀ i, t^(a i.val)*coord v i=0
  bounds : ∀ v, (∃ w, S.f w=v) ↔ ∀ i, t^(beta N r a i.val) ∣ coord v i

namespace Diag
variable (d : Diag S t N r n a) (c : ChainRing t N) (h : Valid N r a)

def scaled (v : Fin n → B) := fun i : Fin n => t^(N-a i.val)*v i
def scale : (Fin n → B) →ₗ[B] (Fin n → B) where
  toFun := scaled (t:=t) (N:=N) (a:=a)
  map_add' := by intros;ext;simp [scaled,mul_add]
  map_smul' := by intros;ext;simp [scaled];ring

def lift (c : ChainRing t N) (h : Valid N r a) :
    (Fin n → B) →ₗ[B] LinearMap.ker S.g.hom :=
  (d.coord.symm.toLinearMap.comp (scale (t:=t) (N:=N) (a:=a))).codRestrict _ (by
    intro v
    apply (d.cycles _).mpr
    intro i
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    change t^a i.val*(t^(N-a i.val)*v i)=0
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (h.cap _),c.nil,zero_mul])

theorem coord_lift (v : Fin n → B) (i : Fin n) :
    d.coord (d.lift c h v).val i=t^(N-a i.val)*v i := by
  change d.coord (d.coord.symm _) i=_
  rw [LinearEquiv.apply_symm_apply];rfl

def classes (d : Diag S t N r n a) (c : ChainRing t N) (h : Valid N r a) := (cl S).hom.comp (d.lift c h)

theorem onto : Function.Surjective (d.classes c h) := by
  intro y
  obtain ⟨v,rfl⟩ := cl_surj S y
  have h0 := (d.cycles v.val).mp v.property
  have hd (i : Fin n) : t^(N-a i.val) ∣ d.coord v.val i := by
    rw [←c.divide (h.cap _) le_rfl,h0]
    exact dvd_zero _
  choose w hw using hd
  have eq : d.lift c h w=v := by
    apply Subtype.ext
    apply d.coord.injective
    ext i
    rw [d.coord_lift,←hw]
  exact ⟨w,by change cl S (d.lift c h w)=_; rw [eq]⟩

theorem kernel : LinearMap.ker (d.classes c h)=LinearMap.ker (reduce t n (len N r a)) := by
  ext v
  change cl S (d.lift c h v)=0 ↔ reduce t n (len N r a) v=0
  rw [cl_zero_iff,d.bounds,reduce_ker]
  apply forall_congr'
  intro i
  have hi := h.compat i.val
  have cap := h.cap i.val
  have ub : beta N r a i.val≤N := min_le_left _ _
  rw [d.coord_lift,c.divide (by omega) ub,show beta N r a i.val-(N-a i.val)=len N r a i.val by
    unfold len;omega]

def iso (d : Diag S t N r n a) (c : ChainRing t N) (h : Valid N r a) : S.homology ≃ₗ[B] Blocks t n (len N r a) :=
  ((d.classes c h).quotKerEquivOfSurjective (d.onto c h)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (d.kernel c h)).trans
      ((reduce t n (len N r a)).quotKerEquivOfSurjective (reduce_onto _ _ _)))
end Diag
end
end SmithJet
