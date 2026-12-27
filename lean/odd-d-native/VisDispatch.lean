import VisMargin
import VisPass
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders
variable {K : Type*} [Field K] {n a b l j m : ℕ} {x y z : K⟦X⟧}

def Ordinary (m a b l : ℕ) := l≤a*(m+1) ∨ b+b≠a*(m+m+1)

def Score (n m a b j : ℕ) (x y z : K⟦X⟧) :=
  j≤a*(m+1) ∧ Basic n a b j x y z (z^m)

theorem range (hm : 0<m) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z) (oy : Tr n b y)
    (jet : X^n ∣ F (m+m+1) x y z) (dj : j≤depth (m+m+1) l a b)
    (region : Ordinary m a b l ∨ j≤a*(m+1)) :
    Score n m a b j x y z ↔ X^(n+j) ∣ F (m+m+1) x y z := by
  constructor
  · exact fun ⟨hi,h⟩ => (basic ox ln oz oy jet dj hi).mp h
  intro high
  have jl : j≤l := dj.trans (min_le_left _ _)
  have hj : j≤a*(m+1) := by
    by_contra bad
    have tie := forced (by omega : 3≤m+m+1) ox ln oz oy jl
      (by rw [show a*(m+m+1+1)=a*(m+1)+a*(m+1) by ring];omega) high
    unfold Ordinary at region
    omega
  exact ⟨hj,(basic ox ln oz oy jet dj hj).mpr high⟩

variable [NeZero (2:K)]

theorem measured (hm : 0<m) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z) (oy : Tr n b y)
    (jet : X^n ∣ F (m+m+1) x y z) (j : ℕ) (region : Ordinary m a b l ∨ j≤a*(m+1)) :
    At (m+m+1) n (n+j) x y z ↔ Score n m a b (min j (depth (m+m+1) l a b)) x y z := by
  rw [any_step (by omega : 3≤m+m+1) ox ln oz oy]
  exact (range hm ox ln oz oy jet (min_le_right _ _)
    (region.imp_right fun h => (min_le_left _ _).trans h)).symm

theorem detector (hm : 0<m) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z) (oy : Tr n b y)
    (jet : X^n ∣ F (m+m+1) x y z) (region : Ordinary m a b l) :
    (Arc (m+m+1) n x y z ↔ Score n m a b (depth (m+m+1) l a b) x y z) ∧
    ∀ j, At (m+m+1) n (n+j) x y z ↔ Score n m a b (min j (depth (m+m+1) l a b)) x y z :=
  ⟨(arc (by omega : 3≤m+m+1) ox ln oz oy).trans
    (range hm ox ln oz oy jet le_rfl (Or.inl region)).symm,
    fun j => measured hm ox ln oz oy jet j (Or.inl region)⟩

omit [NeZero (2:K)] in
theorem margin (hm : 0<m) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z) (oy : Tr n b y)
    (jet : X^n ∣ F (m+m+1) x y z) (region : Ordinary m a b l ∨ j≤a*(m+1)) :
    (Jacobian (m+m+1) j x y z ∧ X^(n+j) ∣ F (m+m+1) x y z) ↔
      j≤depth (m+m+1) l a b ∧ Score n m a b j x y z := by
  have h := jac_margin (by omega : 3≤m+m+1) ox ln oz oy (j:=j)
  constructor
  · rintro ⟨q,r⟩
    have dep := (h r).mp q
    exact ⟨dep,(range hm ox ln oz oy jet dep region).mpr r⟩
  rintro ⟨dep,e⟩
  have r := (range hm ox ln oz oy jet dep region).mp e
  exact ⟨(h r).mpr dep,r⟩
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.range
#print axioms DFour.Odd.Vis.measured
#print axioms DFour.Odd.Vis.detector
#print axioms DFour.Odd.Vis.margin
