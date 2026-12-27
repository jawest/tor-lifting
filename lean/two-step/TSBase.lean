import DRBase
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
open PowerSeries Matrix SmithJet
namespace TwoStep
noncomputable section
variable {k : Type} [Field k] {m n l : Type} [Fintype n] {N : ℕ}

def Near (N : ℕ) (A B : Matrix m n k⟦X⟧) : Prop :=
  ∀ i j, X^N ∣ A i j - B i j

def High (N : ℕ) (A : Matrix m l k⟦X⟧) : Prop := ∀ i j, X^N ∣ A i j

def dot (v : n → k⟦X⟧) (B : Matrix n l k⟦X⟧) (j : l) :=
  ∑ t, v t * B t j

omit [Fintype n] in
theorem pivot (A : Matrix m n k⟦X⟧) (h : ¬ High N A) :
    ∃ (i : m) (j : n) (d : ℕ) (v : n → k⟦X⟧), d < N ∧
      (∀ k t, X^d ∣ A k t) ∧ A i j ∣ X^d ∧
      (∀ t, A i t = A i j * v t) ∧ v j = 1 := by
  classical
  have hp : ∃ d : ℕ, ¬ High (d+1) A := by
    cases N with
    | zero => exact (h (fun i j => by simp)).elim
    | succ t => exact ⟨t,h⟩
  let d := Nat.find hp
  have hd : ¬ High (d+1) A := Nat.find_spec hp
  have lower : High d A := by
    cases he : d with
    | zero => intro i j; simp
    | succ t => exact not_not.mp (Nat.find_min hp (show t < d by omega))
  have lt : d < N := by
    by_contra! hh
    exact h fun i j => dvd_trans (pow_dvd_pow _ hh) (lower i j)
  unfold High at hd
  push_neg at hd
  obtain ⟨i,j,hij⟩ := hd
  have nz : A i j ≠ 0 := fun e => hij (e.symm ▸ dvd_zero _)
  have small : A i j ∣ X^d := by
    obtain ⟨u,hu⟩ := lower i j
    have eu : IsUnit u := by
      rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h0
      have hh := X_dvd_iff.mpr h0
      exact hij (by rw [hu,pow_succ]; exact mul_dvd_mul_left _ hh)
    rw [hu]
    obtain ⟨v,hv⟩ := (eu.dvd : u ∣ 1)
    exact ⟨v,by rw [mul_assoc,← hv,mul_one]⟩
  choose v hv using fun t => dvd_trans small (lower i t)
  exact ⟨i,j,d,v,lt,lower,small,hv,mul_left_cancel₀ nz (by rw [← hv,mul_one])⟩


def Arc (N : ℕ) (A : Matrix m n k⟦X⟧) (B : Matrix n l k⟦X⟧) : Prop :=
  ∃ A' B', Near N A' A ∧ Near N B' B ∧ A' * B' = 0

def Lift (N M : ℕ) (A : Matrix m n k⟦X⟧) (B : Matrix n l k⟦X⟧) : Prop :=
  ∃ A' B', Near N A' A ∧ Near N B' B ∧ High M (A' * B')

set_option maxHeartbeats 1000000 in
theorem repairAux (s : Finset m) (A : Matrix m n k⟦X⟧) (B : Matrix n l k⟦X⟧)
    (support : ∀ i ∉ s, ∀ j, A i j = 0) (high : High (2*N-1) (A*B)) :
    ∃ A' B', Near N A' A ∧ Near N B' B ∧ A'*B' = 0 ∧
      (∀ j, (∀ i, A i j = 0) → ∀ i, A' i j = 0) := by
  classical
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases stop : High N A
    · exact ⟨0,B,fun i j => by simpa using stop i j, fun i j => by simp,
        Matrix.zero_mul _,fun j _ i => rfl⟩
    obtain ⟨i,j,d,v,lt,lower,small,hv,one⟩ := pivot A stop
    have nz : A i j ≠ 0 := by
      intro h
      rw [h,zero_dvd_iff] at small
      exact (pow_ne_zero d X_ne_zero) small
    have mem : i ∈ s := Classical.byContradiction fun h => nz (support i h j)
    have eqn (t : l) : A i j * dot v B t = (A*B) i t := by
      simp only [dot, Finset.mul_sum,← mul_assoc,← hv,Matrix.mul_apply]
    have row (t : l) : X^N ∣ dot v B t := by
      apply (mul_dvd_mul_iff_left nz).mp
      rw [eqn]
      have tmp : A i j * X^N ∣ (X : k⟦X⟧)^(d+N) := by
        rw [pow_add]; exact mul_dvd_mul small (dvd_refl _)
      exact tmp.trans ((pow_dvd_pow (X:k⟦X⟧) (show d+N ≤ 2*N-1 by omega)).trans (high i t))
    let C : Matrix m n k⟦X⟧ := Matrix.of (fun k t => A k t - A k j * v t)
    have rest : ∀ k ∉ s.erase i, ∀ t, C k t = 0 := by
      intro k hk t
      by_cases e : k = i
      · subst k; exact sub_eq_zero.mpr (hv t)
      have h : k ∉ s := fun hh => hk (Finset.mem_erase.mpr ⟨e,hh⟩)
      simp [C,support k h]
    have hc : High (2*N-1) (C*B) := by
      intro k t
      have ec : (C*B) k t = (A*B) k t - A k j * dot v B t := by
        simp only [C,Matrix.mul_apply,Matrix.of_apply,sub_mul,Finset.sum_sub_distrib,
          dot,Finset.mul_sum,mul_assoc]
      rw [ec]
      obtain ⟨w,hw⟩ := dvd_trans small (lower k j)
      refine dvd_sub (high k t) ?_
      rw [hw,mul_comm (A i j),mul_assoc,eqn]
      exact dvd_mul_of_dvd_right (high i t) _
    obtain ⟨G,D,ng,nd,zero,col⟩ := ih _ (Finset.erase_ssubset mem) C rest hc
    have gj : ∀ k, G k j = 0 := col j (by intro k; simp [C,one])
    let F : Matrix m n k⟦X⟧ := Matrix.of (fun k t => G k t + A k j * v t)
    let H : Matrix n l k⟦X⟧ := Matrix.of (fun k t => D k t - if k=j then dot v D t else 0)
    refine ⟨F,H,?_,?_,?_,?_⟩
    · intro k t
      have h : F k t - A k t = G k t - C k t := by
        simp only [F,C,Matrix.of_apply]; abel
      rw [h]; exact ng k t
    · intro k t
      have nearRow : X^N ∣ dot v D t - dot v B t := by
        unfold dot
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun u _ => by
          rw [←mul_sub]; exact dvd_mul_of_dvd_right (nd u t) _
      have rd := dvd_add nearRow (row t)
      rw [sub_add_cancel] at rd
      change _ ∣ D k t - (if k = j then dot v D t else 0) - B k t
      rw [sub_right_comm]
      exact dvd_sub (nd k t) (by split; exact rd; exact dvd_zero _)
    · apply Matrix.ext
      intro k t
      have gh : (G * H) k t = (G * D) k t - G k j * dot v D t := by
        simp [H,Matrix.mul_apply,mul_sub,Finset.sum_sub_distrib,mul_ite]
      have vh : dot v H t = 0 := by
        simp [dot,H,mul_sub,Finset.sum_sub_distrib,mul_ite,one]
      have fh : (F * H) k t = (G*H) k t + A k j * dot v H t := by
        simp only [F,Matrix.of_apply,Matrix.mul_apply,add_mul,Finset.sum_add_distrib,
          dot,Finset.mul_sum,mul_assoc]
      rw [fh,gh,vh,zero,gj]; simp
    · intro t empty k
      have vt : v t = 0 := (mul_eq_zero.mp ((hv t).symm.trans (empty i))).resolve_left nz
      have gz := col t (by intro a; simp [C,empty,vt])
      simp [F,gz,vt]
end
end TwoStep
