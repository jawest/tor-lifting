import DetProfile419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

def minors (X : Matrix ι ι R) : Ideal R :=
  Ideal.span (Set.range fun p : ι × ι => X.adjugate p.1 p.2)

theorem entry (X : Matrix ι ι R) (i j : ι) : X.adjugate i j ∈ minors X :=
  Ideal.subset_span ⟨(i,j),rfl⟩
theorem mul_le (P X Q : Matrix ι ι R) : minors (P*X*Q)≤minors X := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change (P*X*Q).adjugate i j ∈ minors X
  rw [adjugate_mul_distrib,adjugate_mul_distrib,Matrix.mul_apply]
  apply Submodule.sum_mem
  intro a _
  apply Ideal.mul_mem_left
  rw [Matrix.mul_apply]
  apply Submodule.sum_mem
  intro b _
  exact Ideal.mul_mem_right _ _ (entry X _ _)

open AToricJetSpecialize419 AToricPlateauRing419
variable (k : Type) [Field k] (N : ℕ) (a : ι → ℕ)
local notation "J" => D k N
local notation "τ" => t k N

variable (Y : Matrix ι ι (D k N)) (P Q : (Matrix ι ι (D k N))ˣ)
  (e : Y=P.val*diagJet k N a*Q.val)
include e in
theorem content {p : ι} (top : ∀i,a i≤a p) :
    minors Y = Ideal.span {τ^(∑j ∈ Finset.univ.erase p,a j)} := by
  have u : minors Y=minors (diagJet k N a) := by
    apply le_antisymm (by rw [e];exact mul_le _ _ _)
    have b := mul_le P.inv Y Q.inv
    rw [e,←Matrix.mul_assoc,←Matrix.mul_assoc,P.inv_val,Matrix.one_mul,Matrix.mul_assoc,Q.val_inv,Matrix.mul_one] at b
    rw [e];exact b
  rw [u]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    change _∣ (diagJet k N a).adjugate i j
    rw [diagJet,adjugate_diagonal]
    by_cases w : i=j
    · subst j;rw [diagonal_apply_eq,Finset.prod_pow_eq_pow_sum]
      have a₁ := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
      have a₂ := Finset.sum_erase_add Finset.univ a (Finset.mem_univ p)
      have := top i
      exact pow_dvd_pow _ (by omega)
    · rw [diagonal_apply_ne _ w];exact dvd_zero _
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h := entry (diagJet k N a) p p
    rw [diagJet,adjugate_diagonal,diagonal_apply_eq,Finset.prod_pow_eq_pow_sum] at h
    exact h

include e in
theorem bit {p : ι} (cap : ∀i,a i≤N) (h : N≤∑i,a i) (top : ∀i,a i≤a p) :
    τ^(len N a p) ∈ minors Y ↔ a p=N := by
  rw [content k N a Y P Q e top,Ideal.mem_span_singleton]
  let b := ∑j ∈ Finset.univ.erase p,a j
  have eq : τ^b=τ^(min N b) := by
    by_cases d : b≤N
    · rw [min_eq_right d]
    rw [t_power_zero k (by omega : N≤b),min_eq_left (by omega : N≤b),t_nil]
  change τ^b ∣ τ^(len N a p) ↔ _
  rw [eq,dvd_pow_iff k N _ _ (min_le_left _ _)]
  exact (profile cap h top).2.1.symm
end Det419
