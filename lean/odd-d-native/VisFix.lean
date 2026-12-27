import VisJet
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders
variable {K : Type*} [Field K] [NeZero (2:K)] {n a b l j p : ℕ} {x y z w : K⟦X⟧}

theorem patch (oy : DJet.Val y b) (bn : b<n) (near : X^(n+b) ∣ w) :
    ∃ Y, X^n ∣ Y-y ∧ Y^2=y^2+w := by
  obtain ⟨A,hA,e⟩ := oy
  obtain ⟨q,d,h⟩ := DJet.correct (g:=-(y^2+w)) bn A hA e (by
    rw [show y^2 + -(y^2+w)= -w by ring,dvd_neg];exact near)
  exact ⟨q,d,by rw [←sub_eq_zero,sub_eq_add_neg];exact h⟩

theorem adjustY (oz : DJet.Val z a) (oy : DJet.Val y b) (bn : b<n)
    (near : X^(n+(a+b)) ∣ F p x y z) : Arc p n x y z := by
  obtain ⟨u,h⟩ := (scale oz _).mpr (dvd_trans (pow_dvd_pow _ (by omega : a≤n+(a+b))) near)
  rw [h,show n+(a+b)=a+(n+b) by omega,cancel oz] at near
  obtain ⟨Y,d,e⟩ := patch oy bn near
  refine ⟨x,Y,z,by simp,d,by simp,?_⟩
  unfold F at h ⊢
  linear_combination h-z*e

theorem adjustZ (hp : 3≤p) (oz : Tr n a z) (oy : DJet.Val y b)
    (ba : b<a) (near : X^(n+(b+b)) ∣ F p x y z) : Arc p n x y z := by
  have az := oz.le
  have h : DJet.Val (y^2-z^p) (b+b) := by
    have ap := Nat.mul_le_mul_left a hp
    rw [sq]
    apply (oy.mul oy).close (by omega : b+b<b+b+1)
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg]
    apply dvd_trans (pow_dvd_pow _ (by omega : b+b+1≤a*p))
    rw [pow_mul];exact pow_dvd_pow_of_dvd oz.div _
  obtain ⟨u,hu⟩ := (scale h _).mpr (dvd_trans (pow_dvd_pow _ (by omega : b+b≤n+(b+b))) near)
  rw [hu,add_comm n,cancel h] at near
  let Z := z+u
  have dz : X^n ∣ Z-z := by simpa [Z] using near
  have e := pow_near oz.div (shift oz dz) dz (p-1)
  rw [Nat.sub_add_cancel (by omega : 1≤p)] at e
  have ge := Nat.le_mul_of_pos_right a (by omega : 0<p-1)
  obtain ⟨Y,d,eq⟩ := patch oy (by omega : b<n)
    (dvd_trans (pow_dvd_pow _ (by omega : n+b≤n+a*(p-1))) e)
  refine ⟨x,Y,Z,by simp,d,dz,?_⟩
  unfold F at hu ⊢
  rw [eq,show Z=z+u from rfl]
  linear_combination hu

theorem fix (hp : 3≤p) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z)
    (oy : Tr n b y) (dj : j=depth p l a b) (near : X^(n+j) ∣ F p x y z) :
    Arc p n x y z := by
  unfold depth at dj
  by_cases jl : j=l
  · obtain ⟨u,hu,hx⟩ := ox
    rw [jl] at near
    obtain ⟨q,d,h⟩ := DJet.correct (g:=-(z*(y^2-z^p))) ln u hu hx
      (by rwa [←sub_eq_add_neg])
    exact ⟨q,y,z,d,by simp,by simp,by rw [F,sub_eq_add_neg];exact h⟩
  by_cases ja : j=a+b
  · exact adjustY (oz.val (by omega)) (oy.val (by omega)) (by omega) (by rwa [←ja])
  by_cases jb : j=b+b
  · exact adjustZ hp oz (oy.val (by omega)) (by omega) (by rwa [←jb])
  have ap := Nat.mul_le_mul_left a hp
  by_cases za : a=0
  · have us := oz.val (by omega)
    have d := dvd_trans (pow_dvd_pow _ (by omega : 1≤n+j)) near
    have xx := ox.dvd.mpr (by omega : 1≤l)
    have yy := dvd_trans (pow_dvd_pow _ (by omega : 1≤b)) oy.div
    rw [form] at d
    have top : X^(1:ℕ) ∣ z^(p+1) := by
      simpa only [sq,add_sub_cancel_left] using dvd_sub d (dvd_sub (dvd_mul_of_dvd_left xx x) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left yy y) z))
    obtain ⟨w,h,eq⟩ := us
    rw [eq,za,pow_zero,one_mul] at top
    have := (DJet.Val.power (k:=K) 0).dvd.mp
      (DJet.drop_unit (h.pow (p+1)) (by simpa using top : X^1 ∣ X^0*w^(p+1)))
    omega
  have f := forced hp ox ln oz oy (by omega : j≤l) (by rw [Nat.mul_succ];omega) near
  omega

end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.patch
#print axioms DFour.Odd.Vis.adjustY
#print axioms DFour.Odd.Vis.adjustZ
#print axioms DFour.Odd.Vis.fix
