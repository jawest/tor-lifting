import QRCount
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N p c : ℕ} (q : Shape V E)

/-- Reindex the labeled blocks only. Neither endpoints nor parallel arrows
are identified. -/
structure Layout where
  m : V → ℕ
  t : V → ℕ
  rows : ∀ v, Out q v ≃ Fin (m v)
  cols : ∀ v, Inp q v ≃ Fin (t v)

def numbering [Fintype E] : Layout q := by
  classical
  exact ⟨_,_,fun v => Fintype.equivFin (Out q v),fun v => Fintype.equivFin (Inp q v)⟩

variable {q} (w : Layout q) (D : Rep q k)
def outer (v : V) : Mat (w.m v) (q.dim v) k⟦X⟧ :=
  (outgoing q D v).submatrix (w.rows v).symm id
def inner (v : V) : Mat (q.dim v) (w.t v) k⟦X⟧ :=
  (incoming q D v).submatrix id (w.cols v).symm

def pickO (e : E) := (w.rows (q.src e)) ∘ (row q (e:=e) rfl)
def pickI (e : E) := (w.cols (q.dst e)) ∘ (col q (f:=e) rfl)

theorem getO (e : E) : (outer w D (q.src e)).submatrix (pickO w e) id = D e := by
  ext i j; simp [pickO,outer,outgoing,row]
theorem getI (e : E) : (inner w D (q.dst e)).submatrix id (pickI w e) = D e := by
  ext i j; simp [pickI,inner,incoming,col]

theorem bounded_frame {m n t : ℕ} (A : Mat m n k⟦X⟧) (B : Mat n t k⟦X⟧)
    (arc : Arc N A B) (va : vis N A ≤ c) (vb : vis N B ≤ p) (fit : p+c ≤ n) :
    ∃ (S : Frame k n p), ∃ L R, Near N L A ∧ Near N R B ∧ L*S.P=0 ∧ S.L*R=0 := by
  obtain ⟨L,R,l,r,h⟩ := arc
  obtain ⟨Y,y,a⟩ := (visible_iff A).mp va
  obtain ⟨Z,z,b⟩ := (visible_iff B).mp vb
  obtain ⟨P,F,_,G,_,u,s⟩ := RankSeq.trim L Y
    (((near_iff _ _).mp y).trans ((near_iff _ _).mp l).symm)
  obtain ⟨_,K,Q,J,eq,t,d⟩ := RankSeq.trim R Z
    (((near_iff _ _).mp z).trans ((near_iff _ _).mp r).symm)
  rw [eq] at t d
  obtain ⟨S,o,i⟩ := frame (P*L) (R*Q)
    (by rw [←Matrix.mul_assoc,Matrix.mul_assoc P L,h,Matrix.mul_zero,Matrix.zero_mul])
    (by rw [u]; exact (a.left F).right G) (by rw [t];exact (b.left K).right J) fit
  exact ⟨S,_,_,(near_iff _ _).mpr (s.trans ((near_iff _ _).mp l)),
    (near_iff _ _).mpr (d.trans ((near_iff _ _).mp r)),o,i⟩

theorem at_vertex (v : V) (arc : Local q N D 0) (vo : vis N (outer w D v) ≤ c)
    (vi : vis N (inner w D v) ≤ p) (fit : p+c ≤ q.dim v) :
    ∃ (S : Frame k (q.dim v) p), ∃ L R, Near N L (outer w D v) ∧ Near N R (inner w D v) ∧
       L*S.P=0 ∧ S.L*R=0 := by
  apply bounded_frame _ _ _ vo vi fit
  obtain ⟨A,B,a,b,h⟩ := arc v
  refine ⟨A.submatrix (w.rows v).symm id,B.submatrix id (w.cols v).symm,
    fun i j => a _ _,fun i j => b _ _,?_⟩
  exact Matrix.ext fun i j => zero_dvd_iff.mp (h ((w.rows v).symm i) ((w.cols v).symm j))
end
end QuiverJet
