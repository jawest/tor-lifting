import VisFix
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders
variable {K : Type*} [Field K] {n a b l j p : ℕ} {x y z : K⟦X⟧}

/-- The two invertible factors 2 on x and zy have been removed. -/
def Jacobian (p j : ℕ) (x y z : K⟦X⟧) :=
  X^j∣x ∧ X^j∣z*y ∧ X^j ∣ ((p+1 : ℕ) : K⟦X⟧)*z^p-y^2

theorem jac_margin (hp : 3≤p) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z)
    (oy : Tr n b y) (near : X^(n+j) ∣ F p x y z) :
    Jacobian p j x y z ↔ j≤depth p l a b := by
  unfold depth Jacobian
  have zp : X^(a*p)∣z^p := by rw [pow_mul];exact pow_dvd_pow_of_dvd oz.div _
  constructor
  · rintro ⟨xx,zy,der⟩
    have jl := ox.dvd.mp xx
    have ab : j≤a+b := by
      by_contra bad
      have gt := ((oz.val (by omega)).mul (oy.val (by omega))).dvd.mp zy
      omega
    have pa : j≤a*p := by
      by_contra bad
      have la := Nat.le_mul_of_pos_right a (by omega : 0<p)
      have he := forced hp ox ln oz oy jl (by rw [Nat.mul_succ];omega) near
      have pa := Nat.mul_le_mul_left a hp
      omega
    have yy : X^j∣y^2 := by
      simpa using dvd_sub (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ pa) zp)
        ((↑(p+1 : ℕ) : K⟦X⟧))) der
    by_contra bad
    rw [sq] at yy
    have vy := oy.val (by omega)
    have := (vy.mul vy).dvd.mp yy
    omega
  intro h
  refine ⟨ox.dvd.mpr (by omega),?_,dvd_sub (dvd_mul_of_dvd_right
    (dvd_trans (pow_dvd_pow _ (by omega : j≤a*p)) zp) _) ?_⟩
  · apply dvd_trans (pow_dvd_pow _ (by omega : j≤a+b))
    rw [pow_add];exact mul_dvd_mul oz.div oy.div
  apply dvd_trans (pow_dvd_pow _ (by omega : j≤b+b))
  rw [pow_add,sq];exact mul_dvd_mul oy.div oy.div

variable [NeZero (2:K)]
omit [NeZero (2:K)] in
theorem geometric (_hp : 3≤p) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z)
    (oy : Tr n b y) (dj : j≤depth p l a b) :
    At p n (n+j) x y z ↔ X^(n+j) ∣ F p x y z := by
  constructor
  · rintro ⟨Q,Y,Z,hx,hy,hz,h⟩
    simpa using dvd_sub h (stable ox ln oz oy dj hx hy hz)
  exact fun h => ⟨x,y,z,by simp,by simp,by simp,h⟩

theorem arc (hp : 3≤p) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z)
    (oy : Tr n b y) :
    Arc p n x y z ↔ X^(n+depth p l a b) ∣ F p x y z := by
  constructor
  · rintro ⟨Q,Y,Z,hx,hy,hz,h⟩
    exact (geometric hp ox ln oz oy le_rfl).mp ⟨Q,Y,Z,hx,hy,hz,by rw [h];exact dvd_zero _⟩
  exact fix hp ox ln oz oy rfl

theorem any_step (hp : 3≤p) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z)
    (oy : Tr n b y) (k : ℕ) :
    At p n (n+k) x y z ↔ X^(n+min k (depth p l a b)) ∣ F p x y z := by
  by_cases e : k≤depth p l a b
  · rw [min_eq_left e];exact geometric hp ox ln oz oy e
  rw [min_eq_right (le_of_not_ge e),←arc hp ox ln oz oy]
  constructor
  · rintro ⟨Q,Y,Z,hx,hy,hz,h⟩
    exact (arc hp ox ln oz oy).mpr ((geometric hp ox ln oz oy le_rfl).mp
      ⟨Q,Y,Z,hx,hy,hz,dvd_trans (pow_dvd_pow _ (by omega)) h⟩)
  rintro ⟨Q,Y,Z,hx,hy,hz,h⟩
  exact ⟨Q,Y,Z,hx,hy,hz,by rw [h];exact dvd_zero _⟩

end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.jac_margin
#print axioms DFour.Odd.Vis.geometric
#print axioms DFour.Odd.Vis.arc
#print axioms DFour.Odd.Vis.any_step
