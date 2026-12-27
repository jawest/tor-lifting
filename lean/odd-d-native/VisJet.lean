import OddGeometry
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders
variable {K : Type*} [Field K] {n a b l p j : ℕ} {x y z : K⟦X⟧}

structure Tr (n a : ℕ) (z : K⟦X⟧) : Prop where
  le : a≤n
  div : X^a∣z
  val : a<n → DJet.Val z a

theorem tr_exists (n : ℕ) (z : K⟦X⟧) : ∃ a, Tr n a z := by
  by_cases h : X^n ∣ z
  · exact ⟨n,le_rfl,h,fun b => by omega⟩
  obtain ⟨a,lt,v⟩ := DJet.truncated h
  exact ⟨a,lt.le,v.dvd.mpr le_rfl,fun _ => v⟩

def depth (p l a b : ℕ) := min l (min (a+b) (min (b+b) (a*p)))

theorem shift (oz : Tr n a z) {Z : K⟦X⟧} (dz : X^n ∣ Z-z) : X^a∣Z := by
  simpa using dvd_add (dvd_trans (pow_dvd_pow _ oz.le) dz) oz.div

theorem form (p : ℕ) (x y z : K⟦X⟧) : F p x y z=x^2-z*y^2+z^(p+1) := by
  rw [F,pow_succ'];ring

theorem stable (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z) (oy : Tr n b y)
    {Q Y Z : K⟦X⟧} (dj : j≤depth p l a b) (dx : X^n ∣ Q-x) (dy : X^n ∣ Y-y)
    (dz : X^n ∣ Z-z) : X^(n+j) ∣ F p Q Y Z-F p x y z := by
  unfold depth at dj
  have qx := pow_near (ox.dvd.mpr le_rfl) ((ox.close ln dx).dvd.mpr le_rfl) dx 1
  have qy := pow_near oy.div (shift oy dy) dy 1
  have qz := pow_near oz.div (shift oz dz) dz p
  have zy : X^(n+j) ∣ Z*Y^2-z*y^2 := by
    rw [show Z*Y^2-z*y^2=(Z-z)*y^2+Z*(Y^2-y^2) by ring]
    apply dvd_add
    · apply dvd_trans (pow_dvd_pow _ (by omega : n+j≤n+(b+b)))
      rw [pow_add,pow_add,sq];exact mul_dvd_mul dz (mul_dvd_mul oy.div oy.div)
    apply dvd_trans (pow_dvd_pow _ (by omega : n+j≤a+(n+b*1)))
    rw [pow_add];exact mul_dvd_mul (shift oz dz) qy
  rw [form,form,add_sub_add_comm,sub_sub_sub_comm]
  exact dvd_add (dvd_sub (dvd_trans (pow_dvd_pow _ (by omega)) qx) zy)
    (dvd_trans (pow_dvd_pow _ (by omega)) qz)

/-- If the residual survives beyond both x and z^(p+1), the y and z orders tie.
In particular the tie is forced whenever j>ra, j≤l, 2r=p+1. -/
theorem forced (_hp : 3≤p) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z)
    (oy : Tr n b y) (jl : j≤l) (hi : a*(p+1)<j+j)
    (near : X^(n+j) ∣ F p x y z) : b+b=a*p := by
  rw [Nat.mul_succ] at hi
  have la := Nat.le_mul_of_pos_right a (by omega : 0<p)
  have az := oz.val (by omega)
  have zv : DJet.Val (z^p) (a*p) := by
    obtain ⟨w,u,h⟩ := az
    exact ⟨w^p,u.pow _,by rw [h,mul_pow,←pow_mul]⟩
  have q : X^(a+(a*p+1)) ∣ z*(y^2-z^p) := by
    rw [show z*(y^2-z^p)=x^2-F p x y z by unfold F;ring]
    apply dvd_sub
    · rw [sq];exact (ox.mul ox).dvd.mpr (by omega)
    exact dvd_trans (pow_dvd_pow _ (by omega)) near
  have h2 := zv.close (by omega : a*p<a*p+1) ((cancel az _ _).mp q)
  rw [sq] at h2
  have eq := h2.dvd.mp (dvd_trans (by rw [pow_add] : X^(b+b)∣X^b*X^b) (mul_dvd_mul oy.div oy.div))
  have by' := oy.val (by omega)
  exact (by'.mul by').unique h2
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.tr_exists
#print axioms DFour.Odd.Vis.shift
#print axioms DFour.Odd.Vis.form
#print axioms DFour.Odd.Vis.stable
#print axioms DFour.Odd.Vis.forced
