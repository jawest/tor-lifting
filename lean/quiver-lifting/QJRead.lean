import QJRank
open PowerSeries Matrix TwoStep SmithJet
namespace QuiverJet
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N : ℕ} (q : Shape V E)
variable {r : E → ℕ} {A : Rep q k} {a : E → ℕ → ℕ}

/-- Arbitrary extensions, with all obstruction depths truncated at the length
of the input. No joint lift data in the right hand side. -/
theorem read_all [Fintype E] (data : Profile q N r A a)
    (R : ∀ v, Matrix (Out q v) (Inp q v) k⟦X⟧)
    (jet : ∀ v, outgoing q A v * incoming q A v = (X:k⟦X⟧)^N • R v) (d : ℕ) :
    Together q N r A (X^(N+d)) ↔
      (∀ v, Depth (cut N X) (red N (outgoing q A v)) (red N (incoming q A v))
        (red N (R v)) (min d N)) ∧
      ∀ i, Active q r i → a i (r i) < N → N+d ≤ pref (a i) (r i+1) := by
  classical
  rw [numeric q data]
  refine and_congr (forall_congr' fun v => ?_) Iff.rfl
  rw [←lift_iff_depth (jet v) (min_le_right d N)]
  rcases le_total d N with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h, ←arc_iff (M:=N+d) (by omega), ←arc_iff (M:=N+N) (by omega)]
end
end QuiverJet
