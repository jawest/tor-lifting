import QRArrow
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N : ℕ} {q : Shape V E}

def Prescribed (N : ℕ) (e : E → ℕ) (A : Rep q k) :=
  ∃ D : Rep q k, (∀ i, Near N (D i) (A i)) ∧ (∀ i, RankSeq.ExactRank (e i) (D i)) ∧
    Paths q D 0

structure Budget (w : Layout q) (N : ℕ) (e : E → ℕ) (A : Rep q k)
    (p c : V → ℕ) : Prop where
  total : ∀ v, p v + c v ≤ q.dim v
  inrank : ∀ v, vis N (inner w A v) ≤ p v
  outrank : ∀ v, vis N (outer w A v) ≤ c v
  recv : ∀ i, e i ≤ p (q.dst i)
  send : ∀ i, e i ≤ c (q.src i)

theorem smaller {a b m n t u : ℕ} {D : Mat m n k⟦X⟧} {B : Mat t u k⟦X⟧}
    (d : RankSeq.ExactRank a D) (x : RankSeq.ExactRank b B)
    {I : Fin m → Fin t} {J : Fin n → Fin u} (eq : B.submatrix I J = D) : a ≤ b := by
  subst D
  by_contra! h
  exact d.2 (fun i j => vanish_more B x.1 h (I ∘ i) (J ∘ j))

variable (w : Layout q) {e : E → ℕ} {A : Rep q k}

theorem necessary (given : Prescribed N e A) :
    Local q N A 0 ∧ (∀ i, vis N (A i) ≤ e i) ∧ ∃ p c, Budget w N e A p c := by
  obtain ⟨D,d,r,u⟩ := given
  choose p pi using fun v => size_witness (inner w D v)
  choose c co using fun v => size_witness (outer w D v)
  refine ⟨global_to_local q d u,fun i => (visible_iff _).mpr ⟨_,d i,(r i).1⟩,
    p,c,?_,?_,?_,fun i => smaller (r i) (pi _) (getI w D i),
    fun i => smaller (r i) (co _) (getO w D i)⟩
  · intro v
    have eq : outer w D v * inner w D v = 0 :=
      Matrix.ext fun i j => zero_dvd_iff.mp (u v ((w.rows v).symm i) ((w.cols v).symm j))
    rw [Nat.add_comm]
    exact RankSeq.capacity _ _ eq (co v).2 (pi v).2
  · intro v
    apply (visible_iff _).mpr
    refine ⟨_,?_,(pi v).1⟩
    intro i j
    exact d ((w.cols v).symm j).1.val _ _
  intro v
  apply (visible_iff _).mpr
  refine ⟨_,?_,(co v).1⟩
  intro i j
  exact d ((w.rows v).symm i).1.val _ _

theorem sufficient {p c : V → ℕ} (arc : Local q N A 0)
    (size : ∀ i, vis N (A i) ≤ e i) (budget : Budget w N e A p c) : Prescribed N e A := by
  choose S L R l r a b using fun v => at_vertex w A v arc
    (budget.outrank v) (budget.inrank v) (budget.total v)
  have one (i : E) : ∃ D, Near N D (A i) ∧ RankSeq.ExactRank (e i) D ∧
      FitsEdge (q:=q) (p:=p) S i D := by
    let O := (L (q.src i)).submatrix (pickO w i) id
    let I := (R (q.dst i)).submatrix id (pickI w i)
    have o : Near N O (A i) := by
      rw [←getO w A i]
      exact fun j t => l _ (pickO w i j) t
    have u : Near N I (A i) := by
      rw [←getI w A i]
      exact fun j t => r _ j (pickI w i t)
    have right : O*(S (q.src i)).P = 0 :=
      Matrix.ext fun j t => congrArg (fun M => M (pickO w i j) t) (a _)
    have left : (S (q.dst i)).L*I = 0 :=
      Matrix.ext fun j t => congrArg (fun M => M j (pickI w i t)) (b _)
    obtain ⟨D,d,low,z,v⟩ := link _ _ _ _ _ o u right left (size i)
    have dst := budget.total (q.dst i)
    have src := budget.total (q.src i)
    have send := budget.send i
    obtain ⟨F,nf,good,g,h,_⟩ := fill_stable (N:=N) _ _ _ (budget.recv i)
      (by omega) (by omega) low z v
    exact ⟨F,(near_iff _ _).mpr (((near_iff _ _).mp nf).trans ((near_iff _ _).mp d)),
      good,g,h⟩
  choose D d rank fits using one
  exact ⟨D,d,rank,paths_of_frames S D fits⟩

theorem prescribed_iff : Prescribed N e A ↔
    Local q N A 0 ∧ (∀ i, vis N (A i) ≤ e i) ∧ ∃ p c, Budget w N e A p c := by
  refine ⟨necessary w,?_⟩
  rintro ⟨a,s,p,c,h⟩
  exact sufficient w a s h
end
end QuiverJet
