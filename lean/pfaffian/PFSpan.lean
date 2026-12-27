import PFMatch
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
namespace SmithJet.Pf
open Finset
noncomputable section
variable {B : Type} [CommRing B] {N n r : ℕ} {a : ℕ → ℕ} {t : B}

def below (I : Finset ℕ) (j : ℕ) := (I.filter fun x => x<j).card
def vec (n r : ℕ) (D : ℕ → ℕ → B) (I : Finset ℕ) (j : Fin n) :=
  if j.val ∈ I then (-1:B)^below I j.val * pf D r (I.erase j.val) else 0

def cof (n r : ℕ) (D : ℕ → ℕ → B) : Submodule B (Fin n → B) :=
  Submodule.span B {v | ∃ I : Finset ℕ, I.card=r+r+1 ∧ I ⊆ range n ∧ v=vec n r D I}

theorem necessary (asc : Monotone a) {v : Fin n → B} (hv : v ∈ cof n r (form t a)) (j : Fin n) :
    t^beta N r a (j.val/2) ∣ v j := by
  induction hv using Submodule.span_induction with
  | zero => exact dvd_zero _
  | add _ _ _ _ h₁ h₂ => exact dvd_add h₁ h₂
  | smul c _ _ h => exact dvd_mul_of_dvd_right h c
  | mem w hw =>
    obtain ⟨I,_,_,rfl⟩ := hw
    rw [vec]
    split
    · apply dvd_mul_of_dvd_right
      by_cases zero : pf (form t a) r (I.erase j.val)=0
      · rw [zero];exact dvd_zero _
      obtain ⟨s,card,e⟩ := pf_support zero
      have out : j.val/2 ∉ s := by
        rw [←mem_twice, e];simp
      rw [←e,pf_mates card]
      exact pow_dvd_pow _ ((min_le_right _ _).trans (skip_min asc s card out))
    exact dvd_zero _

theorem on_axis (j : Fin n) {s : Finset ℕ} (card : s.card=r) (out : j.val/2 ∉ s) :
    let I := insert j.val (twice s)
    vec n r (form t a) I =
      Pi.single j ((-1:B)^below I j.val * t^(∑ i ∈ s,a i)) := by
  intro I
  funext i
  rw [vec,Pi.single_apply]
  by_cases h : i=j
  · subst i
    have eq : I.erase j.val=twice s := erase_insert (mt mem_twice.mp out)
    rw [if_pos rfl,if_pos (show j.val ∈ I from mem_insert_self _ _),eq,pf_mates card]
  rw [if_neg h]
  split
  · suffices pf (form t a) r (I.erase i.val)=0 by rw [this,mul_zero]
    by_contra ne
    obtain ⟨u,_,hu⟩ := pf_support ne
    have inJ : j.val ∈ twice u := by
      rw [hu];exact mem_erase.mpr ⟨Fin.val_ne_of_ne (Ne.symm h),mem_insert_self _ _⟩
    let l := if j.val=2*(j.val/2) then j.val+1 else j.val-1
    have diff : l≠j.val := by unfold l;split <;> omega
    have half : l/2=j.val/2 := by unfold l;split <;> omega
    have p : l ∈ twice u := mem_twice.mpr (half.symm ▸ mem_twice.mp inJ)
    rw [hu] at p
    have m := (mem_erase.mp p).2
    exact out (half ▸ mem_twice.mp ((mem_insert.mp m).resolve_left diff))
  rfl

theorem sufficient (size : 2*(r+1)≤n) (nil : t^N=0) (j : Fin n) :
    Pi.single j (t^beta N r a (j.val/2)) ∈ cof n r (form t a) := by
  let s := pick r (j.val/2)
  obtain ⟨card,out,sub⟩ := picked r (j.val/2)
  let I := insert j.val (twice s)
  have hv : vec n r (form t a) I ∈ cof n r (form t a) := by
    apply Submodule.subset_span
    refine ⟨I,?_,?_,rfl⟩
    · rw [show I=insert j.val (twice s) from rfl,card_insert_of_not_mem (mt mem_twice.mp out),
        card_twice,show s.card=r from card]
    intro k hk
    apply mem_range.mpr
    rcases mem_insert.mp hk with hk|hk
    · exact hk.symm ▸ j.isLt
    have := mem_range.mp (sub (mem_twice.mp hk))
    omega
  rw [on_axis j card out] at hv
  unfold beta
  by_cases h : N≤skip a r (j.val/2)
  · rw [min_eq_left h,nil,Pi.single_zero];exact Submodule.zero_mem _
  rw [min_eq_right (le_of_not_ge h)]
  let c := (-1:B)^below I j.val
  have eq : c*c=1 := by rw [show c=(-1:B)^below I j.val from rfl,←mul_pow,neg_mul_neg,one_mul,one_pow]
  have he : Pi.single j (t^skip a r (j.val/2)) =
      c • (Pi.single j (c*t^skip a r (j.val/2)) : Fin n → B) := by
    funext i
    simp only [Pi.smul_apply,Pi.single_apply,smul_eq_mul]
    split <;> simp [←mul_assoc,eq]
  rw [he]
  exact Submodule.smul_mem _ c hv

theorem cofactor_iff (asc : Monotone a) (size : 2*(r+1)≤n) (nil : t^N=0) (v : Fin n → B) :
    v ∈ cof n r (form t a) ↔ ∀ j,t^beta N r a (j.val/2) ∣ v j := by
  refine ⟨fun h => necessary asc h,fun h => ?_⟩
  have single (i : Fin n) : Pi.single i (v i) ∈ cof n r (form t a) := by
    obtain ⟨w,hw⟩ := h i
    have eq : Pi.single i (v i) = w • (Pi.single i (t^beta N r a (i.val/2)) : Fin n → B) := by
      funext j
      simp only [Pi.single_apply,Pi.smul_apply,smul_eq_mul,hw]
      split <;> simp [mul_comm]
    rw [eq]
    exact Submodule.smul_mem _ w (sufficient size nil i)
  have e : v=∑ i,Pi.single i (v i) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => single i
end
end SmithJet.Pf
