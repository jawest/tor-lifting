import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations
namespace SmithJet
noncomputable section
open PowerSeries
variable {k : Type} [Field k] {n : ℕ}
abbrev ModT (k : Type) [Field k] (n : ℕ) := k⟦X⟧ ⧸ (Ideal.span {X^n} : Ideal k⟦X⟧)
def cut (n : ℕ) : k⟦X⟧ →+* ModT k n := Ideal.Quotient.mk _
theorem null_iff (u : k⟦X⟧) : cut n u=0 ↔ X^n ∣ u :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem sharp {a : ℕ} {u : k⟦X⟧} (e : constantCoeff k u=1) :
    X^n ∣ X^a*u ↔ n≤a := by
  constructor
  · intro h
    by_contra hn
    have s : (X:k⟦X⟧)^a * X ∣ X^a*u := by
      rw [←pow_succ]
      exact dvd_trans (pow_dvd_pow _ (Nat.succ_le_of_lt (lt_of_not_ge hn))) h
    obtain ⟨v,hv⟩ := (mul_dvd_mul_iff_left (pow_ne_zero a X_ne_zero)).mp s
    simp [hv] at e
  exact fun l => dvd_mul_of_dvd_left (pow_dvd_pow _ l) _
end
end SmithJet
