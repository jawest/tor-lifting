import RSIncrease
import RSFormula
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace RankSeq
noncomputable section
variable {k : Type} [Field k] {v e : ℕ → ℕ} {N : ℕ} {A : Maps v k}

def Fits (v e : ℕ → ℕ) :=
  e 0 ≤ v 0 ∧ ∀ i, e i + e (i+1) ≤ v (i+1)

def Generic (N : ℕ) (e : ℕ → ℕ) (A : Maps v k) :=
  ∃ D : Maps v k, (∀ i, Near N (D i) (A i)) ∧ (∀ i, ExactRank (e i) (D i)) ∧
    ∀ i, D i * D (i+1) = 0

theorem complete (fit : Fits v e) (small : ∀ i, Minors 0 (e i + 1) (A i))
    (zero : ∀ i, A i * A (i+1) = 0) : Generic N e A := by
  classical
  let Stage (i : ℕ) := {B : Mat (v i) (v (i+1)) k⟦X⟧ //
    Near N B (A i) ∧ ExactRank (e i) B ∧ B * A (i+1) = 0}
  have initial : Nonempty (Stage 0) := by
    obtain ⟨D,d,r,_,h⟩ := increase (N:=N) (b:=0)
      (0 : Mat 0 (v 0) k⟦X⟧) (A 0) (A 1)
      (fun _ _ => by simp) (small 1) (by simpa using fit.1)
      (fit.2 0) (small 0) (Matrix.zero_mul _) (zero 0)
    exact ⟨⟨D,d,r,h⟩⟩
  have next (i : ℕ) (x : Stage i) : ∃ y : Stage (i+1), x.val * y.val = 0 := by
    obtain ⟨D,d,r,h,g⟩ := increase (N:=N) x.val (A (i+1)) (A (i+2))
      x.property.2.1.1 (small (i+2)) ((Nat.add_comm _ _).trans_le (fit.2 i))
      (fit.2 (i+1)) (small (i+1)) x.property.2.2 (zero (i+1))
    exact ⟨⟨D,d,r,g⟩,h⟩
  let S : (i : ℕ) → Stage i := Nat.rec (motive:=Stage) (Classical.choice initial)
    (fun i x => (next i x).choose)
  exact ⟨fun i => (S i).val,fun i => (S i).property.1,fun i => (S i).property.2.1,
    fun i => (next i (S i)).choose_spec⟩

theorem exact_iff :
    Generic N e A ↔ Fits v e ∧ Together N e A 0 := by
  constructor
  · rintro ⟨D,d,r,h⟩
    obtain ⟨I,J,iI,_,_⟩ := witness (D 0) (r 0).2
    have first : e 0 ≤ v 0 := by simpa using Fintype.card_le_of_injective I iI
    refine ⟨⟨first,fun i => capacity _ _ (h i) (r i).2 (r (i+1)).2⟩,
      D,d,fun i => (r i).1,?_⟩
    intro i j l; rw [h];exact dvd_zero _
  rintro ⟨f,D,d,g,h⟩
  have z (i : ℕ) : D i * D (i+1) = 0 :=
    Matrix.ext (fun j l => zero_dvd_iff.mp (h i j l))
  obtain ⟨S,s,r,u⟩ := complete (N:=N) f g z
  exact ⟨S,fun i => (near_iff _ _).mpr
    (((near_iff _ _).mp (s i)).trans ((near_iff _ _).mp (d i))),r,u⟩

theorem exact_numeric {a : ℕ → ℕ → ℕ} (data : Profile N v e A a) :
    Generic N e A ↔ Fits v e ∧ Formal N A ∧ ∀ i, Active v e i → a i (e i) = N := by
  rw [exact_iff,visible data]

theorem exact_horizon (M : ℕ) (high : 2*N-1 ≤ M)
    (enough : ∀ i, e i < v i → e i < v (i+1) → (e i+1)*(N-1)<M) :
    Generic N e A ↔ Fits v e ∧ Together N e A (X^M) := by
  rw [exact_iff]
  refine and_congr_right' ⟨?_,bound A e high enough⟩
  rintro ⟨D,d,u,h⟩
  exact ⟨D,d,fun i I J => dvd_trans (dvd_zero _) (u i I J),
    fun i j l => dvd_trans (dvd_zero _) (h i j l)⟩
end
end RankSeq
