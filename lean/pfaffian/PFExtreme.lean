import PFOnly
namespace SmithJet.Pf
open Finset
noncomputable section
variable {N r m L : ℕ}

/-- In rank bound 2(r+1) every ambiguous even length pattern occurs.
The first r blocks have order zero. At the next block the failing
profile shifts one unit of valuation out of all later blocks. -/
def exampleOrders (N r m L : ℕ) (bad : Bool) (i : ℕ) :=
  if i<r then 0 else if i=r then L+bad.toNat else if i<m then N-bad.toNat else N

theorem examples (room : L+2≤N) (size : r+1<m) (b : Bool) :
    let a := exampleOrders N r m L b
    Valid N (r+1) a ∧ pref a (r+1+1)=N+L ∧ content N (r+1) a=L+b.toNat ∧
    (∀ i, m ≤ i → a i=N) ∧
    (∀ i<m,len N (r+1) a i=if i<r then 0 else L) := by
  intro a
  have d : b.toNat ≤ 1 := by cases b <;> decide
  have p0 : pref a r=0 := by
    apply sum_eq_zero
    intro i hi
    exact if_pos (mem_range.mp hi)
  have p : pref a (r+1)=L+b.toNat := by
    rw [show pref a (r+1)=pref a r+a r from sum_range_succ _ _,p0,zero_add]
    simp [a,exampleOrders]
  have s : pref a (r+1+1)=N+L := by
    rw [show pref a (r+1+1)=pref a (r+1)+a (r+1) from sum_range_succ _ _,p]
    simp [a,exampleOrders,size];omega
  have v : Valid N (r+1) a := by
    refine ⟨?_,?_,by omega⟩
    · intro i j e;unfold a exampleOrders;split_ifs <;> omega
    intro i;unfold a exampleOrders;split_ifs <;> omega
  have c : content N (r+1) a=L+b.toNat := by unfold content;omega
  refine ⟨v,s,c,?_,?_⟩
  · intro i hi;unfold a exampleOrders;split_ifs <;> omega
  intro i hi
  by_cases h0 : i≤r+1
  · rw [v.first h0,s];unfold a exampleOrders;split_ifs <;> omega
  rw [v.last (by omega : r+1 ≤ i),c]
  unfold a exampleOrders;split_ifs <;> omega

theorem even_collision (k : Type) [Field k] (room : L+2≤N) (size : r+1<m) :
    let a := exampleOrders N r m L false
    let b := exampleOrders N r m L true
    Arc k N (2*m) (r+1) a ∧ ¬Arc k N (2*m) (r+1) b ∧
    (∀ p,Lifts k N (2*m) (r+1) b p ↔ p≤N+L) ∧
    (∀ i<2*m,listLen N (r+1) a i=listLen N (r+1) b i) := by
  intro a b
  have h := examples room size false
  have g := examples room size true
  have sz : 2*(r+1+1)≤2*m := by omega
  have good : a (r+1)=N := by simp [a,exampleOrders]
  have bad : b (r+1)≠N := by simp [b,exampleOrders,size];omega
  rw [arc_test k sz h.1,arc_test k sz g.1,h.1.detect,g.1.detect]
  refine ⟨good,bad,?_,?_⟩
  · intro p;rw [finite_test k sz g.1,g.1.detect,g.1.recover,g.2.1,or_iff_right bad]
  intro i e
  exact (h.2.2.2.2 (i/2) (by omega)).trans (g.2.2.2.2 (i/2) (by omega)).symm
end
end SmithJet.Pf
