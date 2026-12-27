import DRLift
import Mathlib.Tactic.FinCases

namespace SmithJet
namespace Test
def P (i : ℕ) : ℕ := if i=0 then 0 else if i=1 then 1 else 3
def Q (i : ℕ) : ℕ := if i=0 then 0 else if i≤3 then 2 else 3

theorem pv : Valid 3 2 P := by
  constructor
  · intro i j h;unfold P;split_ifs <;> omega
  · intro i; unfold P;split_ifs <;> omega
  decide

theorem qv : Valid 3 2 Q := by
  constructor
  · intro i j h;unfold Q;split_ifs <;> omega
  · intro i; unfold Q;split_ifs <;> omega
  decide

theorem square (k : Type) [Field k] :
    (∀ i : Fin 4, len 3 2 P i.val=len 3 2 Q i.val) ∧
    Arc k 3 4 4 2 P ∧ ¬Arc k 3 4 4 2 Q ∧ Lifts k 3 4 4 2 Q 4 ∧ ¬Lifts k 3 4 4 2 Q 5 := by
  rw [arc_test k (m:=4) (n:=4) (by decide) (by decide) pv,arc_test k (m:=4) (n:=4) (by decide) (by decide) qv,
    finite_test k (m:=4) (n:=4) (by decide) (by decide) qv,finite_test k (m:=4) (n:=4) (by decide) (by decide) qv 5]
  decide

theorem rectangle :
    len 3 2 P 4=1 ∧ content 3 2 P=1 ∧ len 3 2 Q 4=2 ∧ content 3 2 Q=2 := by decide
end Test
end SmithJet
