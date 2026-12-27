import RSGlue
import SYProject
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace RankSeq
noncomputable section
variable {k : Type} [Field k] {N M : ℕ} {v r : ℕ → ℕ}
variable {A : Maps v k} {a : ℕ → ℕ → ℕ}

def Active (v r : ℕ → ℕ) (i : ℕ) := r i < v i ∧ r i < v (i+1)

/-- Profiles are only required on arrows with a genuine minor condition.
Each frame is used on its arrow alone. -/
def Profile (N : ℕ) (v r : ℕ → ℕ) (A : Maps v k) (a : ℕ → ℕ → ℕ) :=
  ∀ i, Active v r i → Nonempty (Normal (a i) (red N (A i))) ∧ SmithJet.Valid N (r i) (a i)

theorem inactive (i : ℕ) (h : ¬ Active v r i) (D : Maps v k) (x : k⟦X⟧) :
    Minors x (r i + 1) (D i) := by
  refine from_inj ?_
  intro I J iI iJ
  apply (h ?_).elim
  exact ⟨by simpa using Fintype.card_le_of_injective I iI,
    by simpa using Fintype.card_le_of_injective J iJ⟩

theorem numeric (data : Profile N v r A a) (M : ℕ) :
    Together N r A (X^M) ↔
      Through N M A ∧ ∀ i, Active v r i → a i (r i) < N →
        M ≤ SmithJet.pref (a i) (r i+1) := by
  rw [finite_test,through_iff]
  apply and_congr_right'
  constructor
  · intro small i act vis
    obtain ⟨⟨s⟩,h⟩ := data i act
    obtain ⟨B,d,g⟩ := small i
    exact s.upper h ((near_iff _ _).mp d) act.1 act.2 vis g
  intro g i
  by_cases act : Active v r i
  · obtain ⟨⟨s⟩,h⟩ := data i act
    rcases (h.cap (r i)).eq_or_lt with eq|lt
    · obtain ⟨B,d,b⟩ := s.ordinary h eq
      exact ⟨B,(near_iff _ _).mpr d,fun I J => dvd_trans (dvd_zero _) (b I J)⟩
    · exact ⟨A i,(near_iff _ _).mpr rfl,s.lower h rfl (g i act lt)⟩
  exact ⟨A i,(near_iff _ _).mpr rfl,inactive i act A _⟩

theorem visible (data : Profile N v r A a) :
    Together N r A 0 ↔ Formal N A ∧ ∀ i, Active v r i → a i (r i) = N := by
  rw [arc_test,formal_iff]
  apply and_congr_right'
  constructor
  · intro small i act
    obtain ⟨⟨s⟩,h⟩ := data i act
    obtain ⟨B,d,g⟩ := small i
    by_contra ne
    have bad := s.upper h ((near_iff _ _).mp d) act.1 act.2
      (lt_of_le_of_ne (h.cap _) ne) (p:=SmithJet.pref (a i) (r i+1)+1)
      (fun I J => dvd_trans (dvd_zero _) (g I J))
    omega
  intro g i
  by_cases act : Active v r i
  · obtain ⟨⟨s⟩,h⟩ := data i act
    obtain ⟨B,d,b⟩ := s.ordinary h (g i act)
    exact ⟨B,(near_iff _ _).mpr d,b⟩
  exact ⟨A i,(near_iff _ _).mpr rfl,inactive i act A _⟩

theorem last (data : Profile N v r A a) (M : ℕ) :
    (Together N r A (X^M) ∧ ¬Together N r A (X^(M+1))) ↔
      (Through N M A ∧ ∀ i, Active v r i → a i (r i) < N →
        M ≤ SmithJet.pref (a i) (r i+1)) ∧
      ((¬ Through N (M+1) A) ∨
        ∃ i, Active v r i ∧ a i (r i) < N ∧ M = SmithJet.pref (a i) (r i+1)) := by
  rw [numeric data,numeric data]
  apply and_congr_right
  rintro ⟨_,lo⟩
  constructor
  · intro fail
    by_cases h : Through N (M+1) A
    · right
      have bad : ¬ ∀ i, Active v r i → a i (r i) < N →
          M+1 ≤ SmithJet.pref (a i) (r i+1) := fun bound => fail ⟨h,bound⟩
      push_neg at bad
      obtain ⟨i,act,lt,p⟩ := bad
      exact ⟨i,act,lt,Nat.le_antisymm (lo i act lt) (by omega)⟩
    exact Or.inl h
  · rintro (bad|⟨i,act,lt,p⟩) ⟨h,up⟩
    · exact bad h
    specialize up i act lt
    omega
end
end RankSeq
