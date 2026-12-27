import VisWindow
import VisDispatch
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders
variable {K : Type*} [Field K] {n a b l j m : ℕ} {x y z : K⟦X⟧}

/-- Number of additional digits requested beyond the two-endpoint and f range. -/
def Detect (n m a b j : ℕ) (x y z : K⟦X⟧) :=
  let c := a*(m+1)
  if j≤c then Basic n a b j x y z (z^m)
  else b+b=a*(m+m+1) ∧ Basic n a b c x y z (z^m) ∧
    Signal n (a*m) (a/2) (j-c) x y z (z^m)

theorem high (hm : 0<m) (ox : DJet.Val x l) (ln : l<n)
    (oz : Tr n a z) (oy : Tr n b y) (dj : j≤depth (m+m+1) l a b)
    (big : a*(m+1)<j) (tie : b+b=a*(m+m+1))
    (start : X^(n+a*(m+1)) ∣ F (m+m+1) x y z) :
    Signal n (a*m) (a/2) (j-a*(m+1)) x y z (z^m) ↔
    X^(n+j) ∣ F (m+m+1) x y z := by
  let q := a/2
  let L := a*m
  have ac : a*(m+1)=L+a := Nat.mul_succ _ _
  have rel : b+b=L+L+a := by rw [tie,Nat.mul_succ,mul_add]
  have aq : a=q+q := by unfold q;omega
  have bl : b=L+q := by omega
  have ge : q≤L := by have := Nat.le_mul_of_pos_right a hm;unfold L;omega
  unfold depth at dj
  obtain ⟨U,uu,ey⟩ := oy.val (by omega)
  obtain ⟨A,ua,ez⟩ := oz.val (by omega)
  obtain ⟨W,ex⟩ := ox.dvd.mpr (by omega : L+q+q≤l)
  have iw := (cancel (DJet.Val.power (k:=K) (L+q+q)) W (j-a*(m+1))).mp
    (by rw [←ex,show L+q+q+(j-a*(m+1))=j by omega];exact ox.dvd.mpr (by omega))
  have eu : z^m=X^L*A^m := by rw [ez,mul_pow,←pow_mul]
  rw [pow_add _ (L+q),pow_add, mul_assoc _ (X^q) (X^q),←sq] at ex
  rw [bl,pow_add] at ey
  rw [aq,pow_add,←sq] at ez
  rw [translate,show n+a*(m+1)=n+(L+q+q) by omega] at start
  have hw := window ua uu (by omega : L+q+q+(n-(L+q+q))=n) ge (by omega : j-a*(m+1)≤q) (by omega)
    iw ex ey ez eu start
  rw [show L+q+q+(j-a*(m+1))=j by omega] at hw
  rw [translate]
  exact hw

theorem test_iff (hm : 0<m) (ox : DJet.Val x l) (ln : l<n)
    (oz : Tr n a z) (oy : Tr n b y) (jet : X^n ∣ F (m+m+1) x y z)
    (dj : j≤depth (m+m+1) l a b) :
    Detect n m a b j x y z ↔ X^(n+j) ∣ F (m+m+1) x y z := by
  unfold Detect
  dsimp only
  split
  · exact basic ox ln oz oy jet dj (by assumption)
  have jc : a*(m+1)<j := by omega
  have eq := basic ox ln oz oy jet (jc.le.trans dj) le_rfl
  rw [eq]
  constructor
  · rintro ⟨tie,st,sig⟩
    exact (high hm ox ln oz oy dj jc tie st).mp sig
  intro near
  have st := dvd_trans (pow_dvd_pow _ (by omega : n+a*(m+1)≤n+j)) near
  have tie := forced (by omega : 3≤m+m+1) ox ln oz oy (dj.trans (min_le_left _ _))
    (by rw [show a*(m+m+1+1)=a*(m+1)+a*(m+1) by ring];omega) near
  exact ⟨tie,st,(high hm ox ln oz oy dj jc tie st).mpr near⟩

theorem full_margin (hm : 0<m) (ox : DJet.Val x l) (ln : l<n)
    (oz : Tr n a z) (oy : Tr n b y) (jet : X^n ∣ F (m+m+1) x y z) (j : ℕ) :
    (Jacobian (m+m+1) j x y z ∧ X^(n+j) ∣ F (m+m+1) x y z) ↔
    j≤depth (m+m+1) l a b ∧ Detect n m a b j x y z := by
  have h := jac_margin (by omega : 3≤m+m+1) ox ln oz oy (j:=j)
  constructor
  · rintro ⟨q,r⟩
    have dep := (h r).mp q
    exact ⟨dep,(test_iff hm ox ln oz oy jet dep).mpr r⟩
  rintro ⟨dep,e⟩
  have r := (test_iff hm ox ln oz oy jet dep).mp e
  exact ⟨(h r).mpr dep,r⟩

theorem full_detector [NeZero (2:K)] (hm : 0<m) (ox : DJet.Val x l) (ln : l<n)
    (oz : Tr n a z) (oy : Tr n b y) (jet : X^n ∣ F (m+m+1) x y z) :
    (Arc (m+m+1) n x y z ↔ Detect n m a b (depth (m+m+1) l a b) x y z) ∧
    ∀ k, At (m+m+1) n (n+k) x y z ↔ Detect n m a b (min k (depth (m+m+1) l a b)) x y z := by
  refine ⟨(arc (by omega : 3≤m+m+1) ox ln oz oy).trans
    (test_iff hm ox ln oz oy jet le_rfl).symm,?_⟩
  intro k
  exact (any_step (by omega : 3≤m+m+1) ox ln oz oy k).trans
    (test_iff hm ox ln oz oy jet (min_le_right _ _)).symm
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.high
#print axioms DFour.Odd.Vis.test_iff
#print axioms DFour.Odd.Vis.full_margin
#print axioms DFour.Odd.Vis.full_detector
