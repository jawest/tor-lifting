import DRQuot
namespace SmithJet.Pf
open CategoryTheory SmithJet.Homology
noncomputable section
variable {B : Type} [CommRing B] {N r n : ℕ} {a : ℕ → ℕ} {t : B}
def listLen (N r : ℕ) (a : ℕ → ℕ) (j : ℕ) := len N r a (j/2)
variable {S : ShortComplex (ModuleCat.{0} B)}
structure Paired (S : ShortComplex (ModuleCat.{0} B)) (t : B) (N r n : ℕ) (a : ℕ → ℕ) where
  coord : S.X₂ ≃ₗ[B] (Fin n → B)
  cycles : ∀ v, S.g v=0 ↔ ∀ i, t^(a (i.val/2))*coord v i=0
  bounds : ∀ v, (∃ w, S.f w=v) ↔ ∀ i, t^(beta N r a (i.val/2)) ∣ coord v i

namespace Paired
variable (d : Paired S t N r n a) (c : ChainRing t N) (h : Valid N r a)

def scaled (v : Fin n → B) := fun i : Fin n => t^(N-a (i.val/2))*v i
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
    change t^a (i.val/2)*(t^(N-a (i.val/2))*v i)=0
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (h.cap _),c.nil,zero_mul])

theorem coord_lift (v : Fin n → B) (i : Fin n) :
    d.coord (d.lift c h v).val i=t^(N-a (i.val/2))*v i := by
  change d.coord (d.coord.symm _) i=_
  rw [LinearEquiv.apply_symm_apply];rfl

def classes (d : Paired S t N r n a) (c : ChainRing t N) (h : Valid N r a) := (cl S).hom.comp (d.lift c h)

theorem onto : Function.Surjective (d.classes c h) := by
  intro y
  obtain ⟨v,rfl⟩ := cl_surj S y
  have h0 := (d.cycles v.val).mp v.property
  have hd (i : Fin n) : t^(N-a (i.val/2)) ∣ d.coord v.val i := by
    rw [←c.divide (h.cap _) le_rfl,h0]
    exact dvd_zero _
  choose w hw using hd
  have eq : d.lift c h w=v := by
    apply Subtype.ext
    apply d.coord.injective
    ext i
    rw [d.coord_lift,←hw]
  exact ⟨w,by change cl S (d.lift c h w)=_; rw [eq]⟩

theorem kernel : LinearMap.ker (d.classes c h)=LinearMap.ker (reduce t n (listLen N r a)) := by
  ext v
  change cl S (d.lift c h v)=0 ↔ reduce t n (listLen N r a) v=0
  rw [cl_zero_iff,d.bounds,reduce_ker]
  apply forall_congr'
  intro i
  have hi := h.compat (i.val/2)
  have cap := h.cap (i.val/2)
  have ub : beta N r a (i.val/2)≤N := min_le_left _ _
  rw [d.coord_lift,c.divide (by omega) ub,show beta N r a (i.val/2)-(N-a (i.val/2))=len N r a (i.val/2) by
    unfold len;omega]
  rfl

def iso (d : Paired S t N r n a) (c : ChainRing t N) (h : Valid N r a) : S.homology ≃ₗ[B] Blocks t n (listLen N r a) :=
  ((d.classes c h).quotKerEquivOfSurjective (d.onto c h)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (d.kernel c h)).trans
      ((reduce t n (listLen N r a)).quotKerEquivOfSurjective (reduce_onto _ _ _)))
end Paired

def comparison {R : Type} [CommRing R] (s : Segment R) (ρ : R →+* B)
    (d : Paired (s.row ρ) t N r n a) (c : ChainRing t N) (h : Valid N r a) :
    s.tor ρ ≃ₗ[B] Blocks t n (listLen N r a) :=
  (s.compare ρ).toLinearEquiv.trans (d.iso c h)

theorem ordered (h : Valid N r a) : Monotone (listLen N r a) :=
  fun _ _ e => h.ordered (Nat.div_le_div_right e)

theorem paired (N r : ℕ) (a : ℕ → ℕ) (i : ℕ) :
    listLen N r a (2*i)=len N r a i ∧ listLen N r a (2*i+1)=len N r a i := by
  unfold listLen; rw [show 2*i/2=i by omega,show (2*i+1)/2=i by omega];simp

theorem odd_readout {m : ℕ} (h : Valid N r a) (hm : r<m) (pad : a m=N) :
    listLen N r a (2*m)=content N r a := (paired N r a m).1.trans (h.rectangle hm.le pad)
end
end SmithJet.Pf
