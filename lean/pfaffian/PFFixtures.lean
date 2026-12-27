import PFAdjacent

namespace SmithJet.Pf.Fixture
noncomputable section
variable (k : Type) [Field k]

def P (L : ℕ) (i : ℕ) := if i=0 then L else L+2
def Q (L : ℕ) (i : ℕ) := if i<2 then L+1 else L+2

theorem pv (L : ℕ) : Valid (L+2) 1 (P L) := by
  constructor
  · intro i j h; unfold P; split_ifs <;> omega
  · intro i; unfold P; split <;> omega
  simp [pref,Finset.sum_range_succ,P]

theorem qv (L : ℕ) : Valid (L+2) 1 (Q L) := by
  constructor
  · intro i j h; unfold Q; split_ifs <;> omega
  · intro i; unfold Q; split <;> omega
  simp [pref,Finset.sum_range_succ,Q];omega

theorem same (L : ℕ) (i : Fin 4) :
    listLen (L+2) 1 (P L) i.val=L ∧ listLen (L+2) 1 (Q L) i.val=L := by
  have e : i.val/2 ≤ 1 := by omega
  rw [listLen,listLen,(pv L).first e,(qv L).first e]
  have ep : pref (P L) (1+1)=L+(L+2) := by simp [pref,Finset.sum_range_succ,P]
  have eq : pref (Q L) (1+1)=L+1+(L+1) := by simp [pref,Finset.sum_range_succ,Q]
  rw [ep,eq]; unfold P Q;split_ifs <;> omega

def collision {B : Type} [CommRing B] (t : B) (L : ℕ) :
    Blocks t 4 (listLen (L+2) 1 (P L)) ≃ₗ[B] Blocks t 4 (listLen (L+2) 1 (Q L)) :=
  LinearEquiv.piCongrRight fun i => by
    rw [(same L i).1,(same L i).2]

theorem contrast (L : ℕ) :
    Arc k (L+2) 4 1 (P L) ∧ ¬Arc k (L+2) 4 1 (Q L) ∧
    (∀ p,Lifts k (L+2) 4 1 (Q L) p ↔ p≤2*L+2) ∧
    listLen (L+2) 1 (P L) 4=L ∧ listLen (L+2) 1 (Q L) 4=L+1 ∧
    listLen (L+1) 1 (chop (L+1) (P L)) 2=L ∧
    listLen (L+1) 1 (chop (L+1) (Q L)) 2=L+1 := by
  have size : 2*(1+1)≤4 := by decide
  rw [arc_test k size (pv L),arc_test k size (qv L),(pv L).detect,(qv L).detect,
      odd_readout (pv L) (by decide : 1<2) (by simp [P]),
      odd_readout (qv L) (by decide : 1<2) (by simp [Q])]
  have fail : Q L 1 ≠ L+2 := by simp [Q]
  refine ⟨by simp [P],fail,?_,?_,?_,?_,?_⟩
  · intro p
    rw [finite_test k size (qv L),(qv L).detect,(qv L).recover]
    simp [pref,Finset.sum_range_succ,Q];omega
  all_goals simp [content,pref,Finset.sum_range_succ,P,Q,listLen,len,beta,skip,pick,chop]

theorem all_first {r : ℕ} {a : ℕ → ℕ} {n : ℕ} (size : 2*(r+1)≤n) (h : Valid 1 r a) :
    Arc k 1 n r a := by
  rw [arc_test k size h,h.detect]
  by_contra ne
  have z : pref a (r+1)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := h.asc (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have := h.cap r
    omega
  have := h.jet;omega
end
end SmithJet.Pf.Fixture
