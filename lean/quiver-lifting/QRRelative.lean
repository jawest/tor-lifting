import QRSolve
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N : ℕ} {q : Shape V E}

/-- Once frames are fixed, fill all missing ranks relative to every arrow
already at its prescribed rank. The entire matrix on each such arrow is fixed. -/
theorem relative (N : ℕ) (p : V → ℕ) (e : E → ℕ) (D : Rep q k)
    (S : ∀ v, Frame k (q.dim v) (p v))
    (recv : ∀ i, e i ≤ p (q.dst i))
    (room : ∀ v, p v ≤ q.dim v)
    (send : ∀ i, e i + p (q.src i) ≤ q.dim (q.src i))
    (size : ∀ i, Minors 0 (e i+1) (D i))
    (fit : ∀ i, FitsEdge (q:=q) (p:=p) S i (D i)) :
    ∃ F : Rep q k, Paths q F 0 ∧ ∀ i, Near N (F i) (D i) ∧
      RankSeq.ExactRank (e i) (F i) ∧ FitsEdge (q:=q) (p:=p) S i (F i) ∧
      (RankSeq.ExactRank (e i) (D i) → F i = D i) := by
  choose F n r l t eq using fun i => fill_stable (N:=N) (S (q.dst i)) (S (q.src i)) (D i)
    (recv i) (room _) (send i) (size i) (fit i).1 (fit i).2
  exact ⟨F,paths_of_frames S F (fun i => ⟨l i,t i⟩),
    fun i => ⟨n i,r i,⟨l i,t i⟩,eq i⟩⟩

/-- Substitute the actual local obstruction classes for the finite pair tests. -/
theorem solve_curvature [Fintype E] (w : Layout q) (e : E → ℕ) (A : Rep q k)
    (R : ∀ v, Matrix (Out q v) (Inp q v) k⟦X⟧)
    (jet : ∀ v, outgoing q A v * incoming q A v = (X:k⟦X⟧)^N • R v) :
    Prescribed N e A ↔
      (∀ v, (boundaries (red N (outgoing q A v)) (red N (incoming q A v))).mkQ
        (red N (R v)) = 0) ∧ (∀ i, vis N (A i) ≤ e i) ∧
      ∀ v, max (vis N (inner w A v)) (demand q.dst e v) +
        max (vis N (outer w A v)) (demand q.src e v) ≤ q.dim v := by
  classical
  rw [solve w,←local_limit q A (le_refl (2*N-1)),local_arc]
  exact and_congr (forall_congr' fun v => arc_iff_zero (jet v)) Iff.rfl
end
end QuiverJet
