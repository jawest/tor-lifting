import RxCells419
noncomputable section
namespace Rect419
open CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {R B : Type} [CommRing R] [CommRing B]
variable (k : Type) [Field k]
abbrev Pol (k : Type) [Field k] := MvPolynomial (I × J) k
abbrev A : Mat (Pol k) := mvPolynomialX I J k

def kill (j : J) := MvPolynomial.aeval (R:=k) fun p : I × J =>
    if p.1=0 ∧ p.2<j then (0 : Pol k) else MvPolynomial.X p
def prior (j : J) : Ideal (Pol k) := Ideal.span ((A k 0) '' {l | l < j})

theorem kill_row (j l : J) :
    kill k j (A k 0 l) = if l<j then 0 else A k 0 l := by
  change kill k j (MvPolynomial.X (0,l))=_
  simp [kill,MvPolynomial.aeval_X,A,mvPolynomialX]

theorem prior_mem (j : J) (v : Pol k) (h : kill k j v = 0) : v ∈ prior k j := by
  let f := Ideal.Quotient.mk (prior k j)
  have e : f.comp (kill k j).toRingHom = f := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [kill]
    · rintro ⟨i,l⟩
      change f (kill k j (MvPolynomial.X (i,l)))=_
      rw [kill,MvPolynomial.aeval_X]
      split
      · next e =>
          obtain ⟨rfl,lt⟩ := e
          rw [map_zero]
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr
            (show MvPolynomial.X (0,l) ∈ prior k j from Ideal.subset_span ⟨l,lt,rfl⟩)).symm
      · rfl
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show f v=0 by
    have t := DFunLike.congr_fun e v
    change f (kill k j v)=f v at t
    rw [←t,h,map_zero])

theorem erase_at (j : J) (v : vec (Pol k)) (h : (A k *ᵥ v) 0=0)
    (tail : ∀l,j<l → v l=0) :
    ∃ w ∈ Bnd (A k), (A k *ᵥ w) 0=0 ∧ w j=v j ∧ ∀l,j<l → w l=0 := by
  have c : v j ∈ prior k j := by
    apply prior_mem
    change (∑l,A k 0 l * v l)=0 at h
    have t := congrArg (kill k j) h
    rw [map_sum,Finset.sum_eq_single j] at t
    · rw [map_mul,kill_row,if_neg (lt_irrefl j),map_zero] at t
      exact (mul_eq_zero.mp t).resolve_left (MvPolynomial.X_ne_zero _)
    · intro l _ ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · rw [map_mul,kill_row,if_pos lt,zero_mul]
      · rw [tail _ gt,mul_zero,map_zero]
    · simp
  suffices gen : ∀ x ∈ prior k j, ∃ w ∈ Bnd (A k), (A k *ᵥ w) 0=0 ∧ w j=x ∧ ∀l,j<l → w l=0 from gen _ c
  intro x cx
  unfold prior at cx
  induction cx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,lt,rfl⟩ := hx
    change l < j at lt
    refine ⟨edge (A k) 0 l j,onEdge _ _ _ _,by rw [edge_apply,mul_comm,sub_self],?_,?_⟩
    · simp [edge,Pi.single_apply,lt.ne']
    · intro p hp;simp [edge,Pi.single_apply,hp.ne',(lt.trans hp).ne']
  | zero => exact ⟨0,Submodule.zero_mem _,by simp,rfl,fun _ _ => rfl⟩
  | add x y _ _ a b =>
    obtain ⟨p,hp,p0,u,pu⟩ := a
    obtain ⟨q,hq,q0,v,qv⟩ := b
    exact ⟨p+q,Submodule.add_mem _ hp hq,by simp [mulVec_add,p0,q0],by simp [u,v],fun i hi => by simp [pu i hi,qv i hi]⟩
  | smul a _ _ b =>
    obtain ⟨p,hp,p0,u,pu⟩ := b
    exact ⟨a • p,Submodule.smul_mem _ _ hp,by simp [mulVec_smul,p0],by simp [u],fun i hi => by simp [pu i hi]⟩
end Rect419
