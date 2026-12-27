import QRLocal
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable {k : Type} [Field k] {N a b n m u : ℕ}

theorem link (S : Frame k m b) (T : Frame k n u) (A O I : Mat m n k⟦X⟧)
    (o : Near N O A) (i : Near N I A) (vo : O*T.P=0) (vi : S.L*I=0)
    (rank : vis N A ≤ a) :
    ∃ D, Near N D A ∧ Minors 0 (a+1) D ∧ S.L*D=0 ∧ D*T.P=0 := by
  obtain ⟨P,Q,h,redP⟩ := splice I O
    (((near_iff _ _).mp o).trans ((near_iff _ _).mp i).symm)
  have redA := redP.trans ((near_iff _ _).mp o)
  obtain ⟨B,r,g⟩ := (visible_iff A).mp rank
  obtain ⟨F,G,H,K,d,t,v⟩ := RankSeq.trim (P*O) B
    (((near_iff _ _).mp r).trans redA.symm)
  refine ⟨F*(P*O),(near_iff _ _).mpr (v.trans redA),?_,?_,?_⟩
  · rw [t]; exact (g.left G).right K
  · rw [d,h,←Matrix.mul_assoc,←Matrix.mul_assoc,vi,Matrix.zero_mul,Matrix.zero_mul]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,vo,Matrix.mul_zero,Matrix.mul_zero]

theorem fill_stable (S : Frame k m b) (T : Frame k n u) (D : Mat m n k⟦X⟧)
    (bnd : a ≤ b) (room : b ≤ m) (fit : a+u ≤ n)
    (small : Minors 0 (a+1) D) (left : S.L*D=0) (right : D*T.P=0) :
    ∃ F, Near N F D ∧ RankSeq.ExactRank a F ∧ S.L*F=0 ∧ F*T.P=0 ∧
      (RankSeq.ExactRank a D → F=D) := by
  by_cases good : RankSeq.ExactRank a D
  · exact ⟨D,(near_iff _ _).mpr rfl,good,left,right,fun _ => rfl⟩
  obtain ⟨F,d,g,l,r⟩ := fill (N:=N) S T D bnd room fit small left right
  exact ⟨F,d,g,l,r,fun h => (good h).elim⟩

variable {V E : Type} {q : Shape V E} {p : V → ℕ}

def FitsEdge (S : ∀ v, Frame k (q.dim v) (p v)) (e : E)
    (D : Mat (q.dim (q.dst e)) (q.dim (q.src e)) k⟦X⟧) :=
  (S (q.dst e)).L * D = 0 ∧ D * (S (q.src e)).P = 0

/-- Independent choices for all labeled arrows suffice. A loop uses
one matrix and the same frame at both ends. -/
theorem paths_of_frames (S : ∀ v, Frame k (q.dim v) (p v)) (F : Rep q k)
    (h : ∀ e, FitsEdge (q:=q) (p:=p) S e (F e)) : Paths q F 0 := by
  have left (v : V) (e : E) (he : q.src e = v) :
      (outgoing q F v).submatrix (row q he) id * (S v).P = 0 := by
    subst v; exact (h e).2
  have right (v : V) (f : E) (hf : q.dst f = v) :
      (S v).L * (incoming q F v).submatrix id (col q hf) = 0 := by
    subst v; exact (h f).1
  rintro v ⟨⟨e,he⟩,i⟩ ⟨⟨f,hf⟩,j⟩
  have z := through _ _ (S v).fullL (S v).fullP (S v).zero _ _ (left v e he) (right v f hf)
  exact zero_dvd_iff.mpr (congrArg (fun D => D i j) z)
end
end QuiverJet
