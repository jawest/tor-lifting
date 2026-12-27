import QRGlobal
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym Finset
open scoped Classical
namespace QuiverJet
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N : ℕ} {q : Shape V E}

def firstStop (N m n : ℕ) (s : ℕ → ℕ) :=
  Nat.find (show ∃ i, m ≤ i ∨ n ≤ i ∨ s i = N from ⟨m,Or.inl le_rfl⟩)

theorem vis_eq {m n : ℕ} {A : Mat m n k⟦X⟧} {s : ℕ → ℕ} (h : Presentation N A s) :
    vis N A = firstStop N m n s := by
  have ok : ∃ i, m ≤ i ∨ n ≤ i ∨ s i = N := ⟨m,Or.inl le_rfl⟩
  exact Nat.le_antisymm ((vis_smith h _).mpr (Nat.find_spec ok))
    (Nat.find_min' ok ((vis_smith h _).mp le_rfl))

variable [Fintype E] (w : Layout q)
def demand (endpt : E → V) (e : E → ℕ) (v : V) :=
  univ.sup (fun i => if endpt i = v then e i else 0)

theorem demand_ge (endpt : E → V) (e : E → ℕ) (i : E) :
    e i ≤ demand endpt e (endpt i) := by
  unfold demand
  have h := le_sup (f:=fun j => if endpt j = endpt i then e j else 0) (mem_univ i)
  simpa using h

theorem demand_le (endpt : E → V) {e : E → ℕ} {u : V → ℕ}
    (le : ∀ i, e i ≤ u (endpt i)) (v : V) : demand endpt e v ≤ u v := by
  apply Finset.sup_le
  intro i _
  split
  · rename_i h; rw [←h]; exact le i
  omega

theorem solve (N : ℕ) (e : E → ℕ) (A : Rep q k) :
    Prescribed N e A ↔ Local q N A (X^(2*N-1)) ∧ (∀ i, vis N (A i) ≤ e i) ∧
      ∀ v, max (vis N (inner w A v)) (demand q.dst e v) +
        max (vis N (outer w A v)) (demand q.src e v) ≤ q.dim v := by
  rw [prescribed_iff w,local_limit q A (le_refl (2*N-1))]
  apply and_congr_right'
  apply and_congr_right'
  constructor
  · rintro ⟨p,c,b⟩ v
    exact (Nat.add_le_add (max_le (b.inrank v) (demand_le _ b.recv v))
      (max_le (b.outrank v) (demand_le _ b.send v))).trans (b.total v)
  intro h
  exact ⟨_,_,h,fun _ => le_max_left _ _,fun _ => le_max_left _ _,
    fun i => (demand_ge _ _ i).trans (le_max_right _ _),
    fun i => (demand_ge _ _ i).trans (le_max_right _ _)⟩

theorem solve_smith (N : ℕ) (e : E → ℕ) (A : Rep q k)
    (f : E → ℕ → ℕ) (i o : V → ℕ → ℕ)
    (hf : ∀ j, Presentation N (A j) (f j))
    (hi : ∀ v, Presentation N (inner w A v) (i v))
    (ho : ∀ v, Presentation N (outer w A v) (o v)) :
    Prescribed N e A ↔ Local q N A (X^(2*N-1)) ∧
      (∀ j, firstStop N (q.dim (q.dst j)) (q.dim (q.src j)) (f j) ≤ e j) ∧
      ∀ v, max (firstStop N (q.dim v) (w.t v) (i v)) (demand q.dst e v) +
        max (firstStop N (w.m v) (q.dim v) (o v)) (demand q.src e v) ≤ q.dim v := by
  rw [solve w]
  simp only [fun j => vis_eq (hf j),fun v => vis_eq (hi v),fun v => vis_eq (ho v)]
end
end QuiverJet
