import VisLevel
import VisEnd
import VisJet

namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b l j m : ℕ} {x y z : k⟦X⟧}

def Endpoint (n a j : ℕ) (x y z u : k⟦X⟧) :=
  if j=0 then True else if j≤a then ITest n (j-1) x y z u else MTest n (j-1) x y z u

def Basic (n a b j : ℕ) (x y z u : k⟦X⟧) :=
  Endpoint n a (min j (max a b)) x y z u ∧ (max a b<j → Test n (a+b-j) x y z u)

theorem translate (m : ℕ) (x y z : k⟦X⟧) :
    F (m+m+1) x y z=x^2-z*(y^2-z*(z^m)^2) := by rw [F,pow_succ' z (m+m),pow_add z m m,sq (z^m)]

theorem bound (oz : Tr n a z) (h : j≤a*(m+1)) :
    X^j ∣ z*z^m := by
  apply dvd_trans (pow_dvd_pow _ h)
  rw [pow_mul,←pow_succ' z];exact pow_dvd_pow_of_dvd oz.div _

theorem endpoint (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z) (oy : Tr n b y)
    (jet : X^n ∣ F (m+m+1) x y z) (mx : j≤max a b)
    (lo : j≤depth (m+m+1) l a b) (hi : j≤a*(m+1)) :
    Endpoint n a j x y z (z^m) ↔ X^(n+j) ∣ F (m+m+1) x y z := by
  unfold depth at lo
  have nz := mt (ox.dvd (N:=n)).mp (by omega)
  rw [translate] at jet ⊢
  cases j with
  | zero => simpa [Endpoint] using jet
  | succ i =>
    have dx := ox.dvd.mpr (by omega : i+1≤l)
    simp only [Endpoint, Nat.succ_ne_zero, if_false,Nat.succ_sub_one]
    split
    · exact Iwidth nz jet dx (dvd_trans (pow_dvd_pow _ (by omega : i+1≤a)) oz.div)
        (dvd_sub (by rw [sq];apply dvd_trans (pow_dvd_pow _ (by omega : i+1≤b+b))
                     rw [pow_add];exact mul_dvd_mul oy.div oy.div)
          (dvd_trans (pow_dvd_pow _ (by omega : i+1≤a)) (dvd_mul_of_dvd_left oz.div _)))
    exact Mwidth nz jet dx (dvd_trans (pow_dvd_pow _ (by omega : i+1≤b)) oy.div) (bound oz hi)

theorem basic (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z) (oy : Tr n b y)
    (jet : X^n ∣ F (m+m+1) x y z)
    (lo : j≤depth (m+m+1) l a b) (hi : j≤a*(m+1)) :
    Basic n a b j x y z (z^m) ↔ X^(n+j) ∣ F (m+m+1) x y z := by
  rw [Basic,endpoint ox ln oz oy jet (min_le_right _ _) ((min_le_left _ _).trans lo)
    ((min_le_left _ _).trans hi)]
  by_cases mj : max a b<j
  case neg =>
    simp only [min_eq_left (le_of_not_gt mj),mj,false_implies,and_true]
  unfold depth at lo
  have vy := oy.val (by omega)
  have vz := oz.val (by omega)
  have du := bound oz hi
  have yz := (scale vy _).mpr (dvd_trans (pow_dvd_pow _ (by omega : b≤j)) du)
  rw [min_eq_right mj.le]
  simp only [translate]
  constructor
  · rintro ⟨st,arrow⟩
    exact (level ox vy vz ln mj.le (by omega) (by omega) yz du st).mp (arrow mj)
  intro reach
  have st := dvd_trans (pow_dvd_pow _ (by omega : n+max a b≤n+j)) reach
  exact ⟨st,fun _ => (level ox vy vz ln mj.le (by omega) (by omega) yz du st).mpr reach⟩

end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.translate
#print axioms DFour.Odd.Vis.bound
#print axioms DFour.Odd.Vis.endpoint
#print axioms DFour.Odd.Vis.basic
