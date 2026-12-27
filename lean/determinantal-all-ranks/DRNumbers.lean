import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SmithJet
open Finset
variable {N r j : ℕ} {a : ℕ → ℕ}
def pref (a : ℕ → ℕ) (r : ℕ) := ∑ i ∈ range r, a i
def pick (r j : ℕ) := if j<r then (range (r+1)).erase j else range r
def skip (a : ℕ → ℕ) (r j : ℕ) := ∑ i ∈ pick r j, a i
def beta (N r : ℕ) (a : ℕ → ℕ) (j : ℕ) := min N (skip a r j)
def len (N r : ℕ) (a : ℕ → ℕ) (j : ℕ) := a j+beta N r a j-N
def content (N r : ℕ) (a : ℕ → ℕ) := min N (pref a r)
def bound (N r : ℕ) (a : ℕ → ℕ) := max (pref (len N r a) (r+1)) (N+len N r a r)

theorem picked (r j : ℕ) :
    (pick r j).card=r ∧ j ∉ pick r j ∧ pick r j ⊆ range (r+1) := by
  unfold pick
  split
  · have h : j ∈ range (r+1) := mem_range.mpr (by omega)
    exact ⟨by rw [card_erase_of_mem h,card_range];omega,by simp,erase_subset _ _⟩
  exact ⟨card_range _,by rw [mem_range];omega,range_mono (by omega)⟩

theorem least_sum {s t : Finset ℕ} (same : s.card=t.card)
    (h : ∀ i ∈ s \ t, ∀ j ∈ t \ s, a i ≤ a j) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ t, a i := by
  have a1 := sum_sdiff (f:=a) (inter_subset_left (s₁:=s) (s₂:=t))
  have a2 := sum_sdiff (f:=a) (inter_subset_right (s₁:=s) (s₂:=t))
  rw [←a1,←a2]
  apply Nat.add_le_add_right
  have eq : (s \ (s ∩ t)).card=(t \ (s ∩ t)).card := by
    have p := card_sdiff_add_card_eq_card (inter_subset_left (s₁:=s) (s₂:=t))
    have q := card_sdiff_add_card_eq_card (inter_subset_right (s₁:=s) (s₂:=t))
    omega
  let e := Fintype.equivOfCardEq (α:=↥(s \ (s ∩ t))) (β:=↥(t \ (s ∩ t)))
    (by simpa using eq)
  rw [←sum_attach,←sum_attach (s:=t \ (s ∩ t))]
  have hh (i : ↥(s \ (s ∩ t))) : a i ≤ a (e i) := by
    have hi := i.property
    have hj := (e i).property
    simp only [mem_sdiff,mem_inter] at hi hj
    exact h _ (mem_sdiff.mpr ⟨hi.1,fun b => hi.2 ⟨hi.1,b⟩⟩) _
      (mem_sdiff.mpr ⟨hj.1,fun b => hj.2 ⟨b,hj.1⟩⟩)
  exact (sum_le_sum (fun i _ => hh i)).trans_eq (Equiv.sum_comp e (fun j => a j.val))

theorem pref_min (asc : Monotone a) (s : Finset ℕ) (h : s.card=r) :
    pref a r ≤ ∑ i ∈ s, a i := by
  apply least_sum (by rw [card_range,h])
  intro i hi j hj
  exact asc (le_trans (mem_range.mp (mem_sdiff.mp hi).1).le
    (le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hj).2)))

theorem skip_min (asc : Monotone a) (s : Finset ℕ) (h : s.card=r) (out : j ∉ s) :
    skip a r j ≤ ∑ i ∈ s, a i := by
  apply least_sum ((picked r j).1.trans h.symm)
  intro i hi k hk
  have l := mem_range.mp ((picked r j).2.2 (mem_sdiff.mp hi).1)
  have ne : k≠j := fun eq => out (eq ▸ (mem_sdiff.mp hk).1)
  have b := (mem_sdiff.mp hk).2
  have i0 := (mem_sdiff.mp hi).1
  unfold pick at b i0
  split at b <;> simp_all only [mem_erase,mem_range] <;> apply asc <;> omega

theorem early {j : ℕ} (h : j≤r) : a j + skip a r j=pref a (r+1) := by
  unfold skip pick pref
  split
  · rw [add_comm,sum_erase_add _ _ (mem_range.mpr (by omega))]
  have e : j=r := by omega
  rw [e,sum_range_succ,add_comm]

structure Valid (N r : ℕ) (a : ℕ → ℕ) : Prop where
  asc : Monotone a
  cap : ∀ i, a i ≤ N
  jet : N≤pref a (r+1)

namespace Valid
variable (h : Valid N r a)
include h

theorem compat (i : ℕ) : N ≤ a i + beta N r a i := by
  have hm := h.jet.trans (pref_min h.asc (insert i (pick r i))
    (by rw [card_insert_of_not_mem (picked r i).2.1,(picked r i).1]))
  rw [sum_insert (picked r i).2.1] at hm
  unfold beta skip
  omega

set_option linter.unusedSectionVars false in
theorem first {i : ℕ} (hi : i≤r) :
    len N r a i=min (a i) (pref a (r+1)-N) := by
  have := early (a:=a) hi
  unfold len beta
  omega

set_option linter.unusedSectionVars false in
theorem last {i : ℕ} (hi : r≤i) :
    len N r a i=a i+content N r a-N := by
  simp [len,beta,skip,pick,not_lt.mpr hi,content,pref]

theorem ordered : Monotone (len N r a) := by
  intro i j ij
  have a1 := h.asc ij
  by_cases jr : j≤r
  · rw [h.first (ij.trans jr),h.first jr];omega
  by_cases ri : r≤i
  · rw [h.last ri,h.last (by omega : r≤j)];omega
  apply le_trans (b:=len N r a r)
  · have := h.asc (by omega : i≤r)
    rw [h.first (by omega : i≤r),h.first (le_refl r)];omega
  have := h.asc (by omega : r≤j)
  rw [h.last (le_refl r),h.last (by omega : r≤j)];omega

theorem rectangle {i : ℕ} (hi : r≤i) (empty : a i=N) : len N r a i=content N r a := by
  rw [h.last hi,empty];omega

theorem detect : len N r a r=content N r a ↔ a r=N := by
  have := h.compat r
  have b := h.cap r
  have e : beta N r a r=content N r a := by simp [beta,skip,content,pick,pref]
  rw [h.last le_rfl]
  omega

theorem recover : bound N r a=pref a (r+1) := by
  let s := pref a (r+1)
  have h0 := h.jet
  have h1 := h.first (le_refl r)
  have h2 : pref (len N r a) (r+1) ≤ pref a (r+1) := by
    apply sum_le_sum
    intro i hi
    rw [h.first (Nat.le_of_lt_succ (mem_range.mp hi))]
    omega
  by_cases e : a r ≤ s-N
  · have eq : pref (len N r a) (r+1)=pref a (r+1) := by
      apply sum_congr rfl
      intro i hi
      have le := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (h.first le).trans (min_eq_left ((h.asc le).trans e))
    unfold bound;omega
  unfold bound;omega
end Valid
end SmithJet
