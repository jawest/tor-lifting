import DetProfile419
import DetTor419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

open Finset

theorem ambiguity {N : ℕ} {a : ι → ℕ} {p : ι}
    (cap : ∀ i, a i≤N) (h : N≤∑i,a i) (top : ∀ i, a i≤a p)
    (fin : a p<N)
    (test : len N a p=N ∨ (∑i,len N a i)=2*len N a p) :
    2≤N ∧ ((∀ i, len N a i=0) ∨
      ∃ i, i≠p ∧ 0<len N a p ∧ len N a p+2≤N ∧ len N a i=len N a p ∧
        a i+a p=N+len N a p ∧ ∀ j, j≠p → j≠i → a j=0) := by
  have ml := (profile cap h top).1
  have le : len N a p≤a p := min_le_left _ _
  have hn : 2≤N := by
    by_contra! small
    have zero : a=0 := funext fun i => by have := top i; change a i=0;omega
    rw [zero] at h
    simp at h
    omega
  refine ⟨hn,?_⟩
  by_cases z : len N a p=0
  · left;intro i;have := ml i;omega
  right
  have ng : ¬∀ i ∈ univ.erase p, ∃ j ∈ (univ.erase p).erase i, 0<a j := by
    intro d
    have := finite_three cap h top fin d
    omega
  push_neg at ng
  obtain ⟨i,hi,none⟩ := ng
  have rem : ∑j ∈ (univ.erase p).erase i, a j = 0 :=
    sum_eq_zero fun j hj => Nat.eq_zero_of_le_zero (none j hj)
  have e := sum_erase_add (univ.erase p) a hi
  have f := sum_erase_add univ a (mem_univ p)
  have it := top i
  refine ⟨i,(mem_erase.mp hi).1,by omega,?_,?_,?_,fun j jp ji =>
    Nat.eq_zero_of_le_zero (none j (mem_erase.mpr ⟨ji,mem_erase.mpr ⟨jp,mem_univ _⟩⟩))⟩ <;>
    unfold len at * <;> omega

def two (p i : ι) (a b : ℕ) (j : ι) := if j=p then a else if j=i then b else 0

theorem total_two {p i : ι} (e : i≠p) (a b : ℕ) : ∑j,two p i a b j = a+b := by
  have hi := mem_erase.mpr ⟨e,mem_univ _⟩
  have rem : ∑j ∈ (univ.erase p).erase i, two p i a b j = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [two,(mem_erase.mp hj).1,(mem_erase.mp (mem_erase.mp hj).2).1]
  rw [←sum_erase_add _ _ (mem_univ p),←sum_erase_add _ _ hi,rem]
  simp [two,e,add_comm]

variable {p i : ι} (e : i≠p) {s N : ℕ} (hs : s+2≤N)
include e hs in
theorem collision :
    let a := two p i N s
    let b := two p i (N-1) (s+1)
    (∀j,a j≤N) ∧ (∀j,b j<N) ∧ a p=N ∧ (∑j,a j)=N+s ∧
    (∑j,b j)=N+s ∧ len N a=two p i s s ∧ len N b=two p i s s := by
  dsimp only
  have f := total_two e N s
  have g := total_two e (N-1) (s+1)
  refine ⟨fun j => ?_,fun j => ?_,by simp [two],f,by omega,?_,?_⟩
  · unfold two;split_ifs <;> omega
  · unfold two;split_ifs <;> omega
  · funext j;unfold len;rw [f];unfold two;split_ifs <;> omega
  · funext j;unfold len;rw [g];unfold two;split_ifs <;> omega

variable (k : Type) [Field k]
include e hs in
theorem native_collision :
    let a := two p i N s
    let b := two p i (N-1) (s+1)
    ∃ (ha : N≤∑j,a j) (hb : N≤∑j,b j),
      Nonempty (Tor k N (diagJet k N a) (det_diag k N a ha) ≅
        Tor k N (diagJet k N b) (det_diag k N b hb)) := by
  obtain ⟨ca,cb,_,ea,eb,la,lb⟩ := collision e hs
  dsimp only
  exact ⟨by omega,by omega,⟨sameTor k N _ _ ca (by omega) (fun j => (cb j).le) (by omega) (la.trans lb.symm)⟩⟩
end Det419
