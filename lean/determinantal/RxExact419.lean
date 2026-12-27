import RxRow419
import RxNative419
noncomputable section
namespace Rect419
open CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {R B : Type} [CommRing R] [CommRing B]
variable (k : Type) [Field k]
local notation "S" => Pol k

theorem row_syzygy (v : vec S) (h : (A k *ᵥ v) 0=0) : v ∈ Bnd (A k) := by
  obtain ⟨p,hp,p0,p2,_⟩ := erase_at k 2 v h (by intro l hl;exact False.elim ((by decide : ∀l : J, ¬2<l) l hl))
  obtain ⟨q,hq,q0,q1,qt⟩ := erase_at k 1 (v-p) (by simp [mulVec_sub,h,p0]) (by
    intro l hl;rw [show l=2 from (by decide : ∀l:J,1<l → l=2) l hl];simp [p2])
  obtain ⟨r,hr,_,r0,rt⟩ := erase_at k 0 (v-p-q) (by simp [mulVec_sub,h,p0,q0]) (by
    intro l hl
    by_cases e : l=1
    · rw [e,Pi.sub_apply,q1,sub_self]
    · rw [show l=2 from (by decide : ∀l:J,0<l → l≠1 → l=2) l hl e];simp [p2,qt 2 (by decide)])
  have E : v=p+q+r := by
    funext l
    by_cases e : l=0
    · rw [e,Pi.add_apply,r0];simp only [Pi.sub_apply,Pi.add_apply];ring
    rw [Pi.add_apply,rt _ ((by decide : ∀l:J,l≠0 → 0<l) l e),add_zero,Pi.add_apply]
    by_cases f : l=1
    · rw [f,q1,Pi.sub_apply];ring
    · rw [show l=2 from (by decide : ∀l:J,l≠0 → l≠1 → l=2) l e f,qt 2 (by decide),add_zero,p2]
  exact E.symm ▸ (Bnd (A k)).add_mem ((Bnd (A k)).add_mem hp hq) hr

def minors : Ideal S := Ideal.span (Set.range fun p : J × J =>
    A k 0 p.1*A k 1 p.2 - A k 0 p.2*A k 1 p.1)
abbrev Ring23 := S ⧸ minors k
abbrev red := Ideal.Quotient.mk (minors k)
abbrev X := (A k).map (red k)

theorem small : Small (X k) := by
  have w (j l : J) : X k 0 j*X k 1 l=X k 0 l*X k 1 j := by
    apply sub_eq_zero.mp
    change red k _*red k _-red k _*red k _=0
    rw [←map_mul,←map_mul,←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(j,l),rfl⟩)
  intro i s j l
  by_cases b : i=s
  · subst s;exact mul_comm _ _
  by_cases c : i=0
  · rw [c,show s=1 from (by decide : ∀i s:I,i≠s → i=0 → s=1) i s b c];apply w
  · rw [show i=1 from (by decide : ∀i:I,i≠0 → i=1) i c,show s=0 from (by decide : ∀i s:I,i≠s → i≠0 → s=0) i s b c,mul_comm,mul_comm (X k 1 l)];apply w

theorem adjust (z : S) (h : z ∈ minors k) :
    ∃ v ∈ Bnd (A k), (A k *ᵥ v) 0=z := by
  unfold minors at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j,l⟩,rfl⟩ := hx
    exact ⟨_,onEdge (A k) 1 l j,by rw [edge_apply];dsimp;ring⟩
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨p,hp,u⟩ := a
    obtain ⟨q,hq,v⟩ := b
    exact ⟨p+q,Submodule.add_mem _ hp hq,by simp [mulVec_add,u,v]⟩
  | smul a _ _ b =>
    obtain ⟨p,hp,u⟩ := b
    exact ⟨a • p,Submodule.smul_mem _ _ hp,by simp [mulVec_smul,u]⟩

theorem universal_exact : (pair (X k) (small k)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro v hv
  change X k *ᵥ v = 0 at hv
  change v ∈ Bnd (X k)
  choose u hu using fun i => Ideal.Quotient.mk_surjective (v i)
  have e : (red k) ∘ u=v := funext hu
  have g : (A k *ᵥ u) 0 ∈ minors k := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change red k _=0
    rw [RingHom.map_mulVec,e];exact congrFun hv 0
  obtain ⟨w,hw,eq⟩ := adjust k _ g
  have f := row_syzygy k (u-w) (by simp [mulVec_sub,eq])
  rw [←e]
  exact map_bnd (A k) (red k) u (by simpa using (Bnd _).add_mem f hw)

variable [Algebra k B] (Y : Mat B) (d : Small Y)
def point (d : Small Y) : Ring23 k →+* B := Ideal.Quotient.lift _ (MvPolynomial.aeval
    (fun p : I × J => Y p.1 p.2)).toRingHom (by
  change minors k ≤ RingHom.ker (MvPolynomial.aeval (R:=k) (fun p : I × J => Y p.1 p.2)).toRingHom
  unfold minors
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨j,l⟩,rfl⟩
  change MvPolynomial.aeval (R:=k) (fun p : I × J => Y p.1 p.2)
    (A k 0 j * A k 1 l - A k 0 l * A k 1 j) = 0
  simp [A,mvPolynomialX,d 0 1 j l])

theorem specialize : (X k).map (point k Y d)=Y := by
  apply Matrix.ext;intro i j
  exact MvPolynomial.aeval_X (R:=k) (fun p : I × J => Y p.1 p.2) (i,j)

def actual : Tor1 (X k) (small k) (point k Y d) ≅ (pair Y d).homology :=
  compareTor _ _ _ (universal_exact k) _ (specialize k Y d) d
end Rect419
