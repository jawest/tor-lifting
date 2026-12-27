import BIShape
import QRSolve
open PowerSeries Matrix TwoStep QuiverJet
namespace Selected
noncomputable section
variable {V E : Type} {k : Type} [Field k] {q : Shape V E}

/-- Exact generic ranks use separate capacity constraints at split vertices.
No common invariant subspace is imposed across unrelated components. -/
theorem ranks [Fintype E] (w : Pattern q) (h : Rect w) (layout : Layout (expand w))
    (N : ℕ) (e : E → ℕ) (A : Rep q k) :
    (∃ D : Rep q k, (∀ i, Near N (D i) (A i)) ∧ (∀ i, RankSeq.ExactRank (e i) (D i)) ∧
      Relations w D 0) ↔
      Local (expand w) N A (X^(2*N-1)) ∧ (∀ i, vis N (A i) ≤ e i) ∧
      ∀ v, max (vis N (QuiverJet.inner layout A v)) (demand (expand w).dst e v) +
        max (vis N (outer layout A v)) (demand (expand w).src e v) ≤ q.dim v.1 := by
  refine Iff.trans ?_ (solve layout N e A)
  exact exists_congr fun D => and_congr_right' (and_congr_right' (relations_iff w h D 0))
end
end Selected
