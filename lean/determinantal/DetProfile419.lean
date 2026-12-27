import DetDiagonal419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

open Finset
variable {N : ℕ} {a : ι → ℕ} {p : ι}
variable (cap : ∀ i, a i≤N) (h : N≤∑i,a i) (top : ∀ i, a i≤a p)
include cap h top

theorem profile :
    (∀ i, len N a i ≤ len N a p) ∧
    (a p = N ↔ min N (∑ i ∈ univ.erase p, a i) ≤ len N a p) ∧
    (a p < N → (∑i,a i) = max (∑i,len N a i) (N+len N a p)) := by
  have v := cap p
  have e := sum_erase_add univ a (mem_univ p)
  have maxl : ∀ i,len N a i≤len N a p := fun i => min_le_min_right _ (top i)
  refine ⟨maxl,by unfold len;omega,fun _ => ?_⟩
  have le : (∑ i,len N a i) ≤ ∑i,a i := sum_le_sum fun _ _ => min_le_left _ _
  by_cases hi : a p≤(∑i,a i)-N
  · have eq : len N a=a := funext fun i => min_eq_left ((top i).trans hi)
    rw [eq];omega
  · unfold len at *;omega

theorem invisible :
    a p = N → (len N a p=N ∨ (∑i,len N a i)=2*len N a p) := by
  intro e
  have r := sum_erase_add univ a (mem_univ p)
  have q := sum_erase_add univ (len N a) (mem_univ p)
  have l := cap p
  have := top p
  by_cases x : N ≤ ∑i ∈ univ.erase p, a i
  · left;unfold len;omega
  right
  have eq : ∑i ∈ univ.erase p, len N a i = ∑i ∈ univ.erase p, a i := by
    apply sum_congr rfl
    intro i hi
    have f := single_le_sum (f:=a) (fun j _ => Nat.zero_le _) hi
    exact min_eq_left (by omega)
  rw [eq] at q
  unfold len at q ⊢
  omega

theorem finite_three (fin : a p<N)
    (third : ∀ i ∈ univ.erase p, ∃ j ∈ (univ.erase p).erase i, 0<a j) :
    len N a p<N ∧ (len N a p=0 ∨ 2*len N a p < ∑i,len N a i) := by
  have maxl := (profile cap h top).1
  refine ⟨lt_of_le_of_lt (min_le_left _ _) fin,?_⟩
  by_cases z : len N a p=0
  · exact .inl z
  right
  have q := sum_erase_add univ (len N a) (mem_univ p)
  have q' := sum_erase_add univ a (mem_univ p)
  by_cases t : ∀ i∈univ.erase p, a i≤(∑i,a i)-N
  · have eq : ∑i ∈ univ.erase p, len N a i = ∑i ∈ univ.erase p, a i := sum_congr rfl (fun i hi => min_eq_left (t i hi))
    rw [eq] at q
    unfold len at q ⊢
    omega
  push_neg at t
  obtain ⟨i,hi,b⟩ := t
  obtain ⟨j,hj,pos⟩ := third i hi
  have e := sum_erase_add (univ.erase p) (len N a) hi
  have f := single_le_sum (f:=len N a) (fun j _ => Nat.zero_le _) hj
  have m := top i
  unfold len at *
  omega

theorem centered (size : 3≤Fintype.card ι) (allpos : ∀ i,0<a i) :
    a p=N ↔ len N a p=N ∨ (0<len N a p ∧ (∑i,len N a i)=2*len N a p) := by
  have v := cap p
  have r := sum_erase_add univ a (mem_univ p)
  have b (i : ι) (hi : i ∈ univ.erase p) : ∃ j ∈ (univ.erase p).erase i, 0<a j := by
    have ne : 0<((univ.erase p).erase i).card := by
      rw [card_erase_of_mem hi,card_erase_of_mem (mem_univ p),card_univ];omega
    obtain ⟨j,hj⟩ := card_pos.mp ne
    exact ⟨j,hj,allpos _⟩
  have ne : 0<(univ.erase p).card := by rw [card_erase_of_mem (mem_univ p),card_univ];omega
  obtain ⟨i,hi⟩ := card_pos.mp ne
  have f := single_le_sum (f:=a) (fun j _ => Nat.zero_le _) hi
  constructor
  · intro e
    have g := invisible cap h top e
    have := allpos i
    unfold len at *
    omega
  · intro t
    by_contra e
    have := finite_three cap h top (by omega) b
    omega
end Det419
