import VisPivot
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders Shift
variable {R : Type*} [CommRing R] {A U W a b B D k j h : R}

theorem pivot_values (c : Laws A U W a b B D k j h) (P S : R)
    (stop : P*S^2*h=0) :
    let x := P*S^2*W
    let y := P*S*U
    let z := S^2*A
    let u := P*a
    x=z*(P*D) ∧ y^2-z*u^2=z*(P*D)^2 ∧
    x=y*(S*B) ∧ z*u=y*(S*b) ∧ z*y=y*((S*B)^2+(S*b)^2) := by
  intro x y z u
  unfold x y z u
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination -P*S^2*c.x
  · linear_combination P^2*S^2*U*c.rel+P^2*S^2*D*c.y-P^2*S^2*a*c.s-
      P^2*S^2*D*c.x+P*U*k*stop
  · linear_combination -P*S^2*c.y
  · linear_combination P*S^2*c.s
  linear_combination P*S^3*U*c.sq+S*U*j*stop

theorem iframe (P h D : R) (v : V R) : IF P h D v=frame (P*h) (scaleI (P*D)) v := by
  ext <;> simp [IF,frame,scaleI];ring

theorem mframe (S h B b : R) (w : Four R) :
    MF S h B b w=frame (S*h) (scaleM (S*B) (S*b)) w := by
  ext <;> simp [MF,frame,scaleM,mat] <;> ring

variable {K : Type*} [Field K] {l q n s : ℕ}
theorem evaluated {A U W a b B D k j : ModT K n}
    (ua : IsUnit A) (uu : IsUnit U) (hn : l+q+q+s=n)
    (c : Laws A U W a b B D k j (cut n X^s)) :
    let t : ModT K n := cut n X
    let x := t^l*(t^q)^2*W
    let y := t^l*t^q*U
    let z := (t^q)^2*A
    let u := t^l*a
    Pivot (I x y z u) (II x y z u) (IF (t^l) (t^s) D) t q q ∧
    Pivot (md x y z u) (me x y z u) (MF (t^q) (t^s) B b) t l q ∧
    Pivot (md x y z u) (me x y z u) (MF (t^q) (t^s) B b) t q l := by
  intro t x y z u
  have stop : t^l*(t^q)^2*t^s=0 := by
    rw [sq,←pow_add,←pow_add,←pow_add,show l+(q+q)+s=n by omega]
    exact (map_pow (cut n) X n).symm.trans ((null_iff _).mpr dvd_rfl)
  obtain ⟨xa,ca,xb,zs,cs⟩ := pivot_values c (t^l) (t^q) stop
  obtain ⟨ci,bi,ri⟩ := ipiv xa ca
  obtain ⟨cm,bm,rm⟩ := mpiv xb zs cs
  have pi := ann_unit ua (ann_cut (k:=K) (n:=n) (l:=q+q) (m:=l+s) (by omega))
    (ann_cut (by omega)) (scaleI (t^l*D))
  have pm := ann_unit uu (ann_pair (ann_cut (k:=K) (n:=n) (l:=l+q) (m:=q+s) (by omega)))
    (ann_pair (ann_cut (by omega))) (scaleM (t^q*B) (t^q*b))
  rw [pow_add,pow_add,←sq] at pi
  rw [pow_add,pow_add] at pm
  refine ⟨pivot pi (safe_pair (safe_cyclic (by omega))) (iframe _ _ _) ci bi ri,
    pivot pm (safe_pair (safe_pair (safe_cyclic (by omega)))) (mframe _ _ _ _) cm bm rm,?_⟩
  have pm' := pm
  rw [show l+q=q+l by omega] at pm'
  exact pivot pm' (safe_pair (safe_pair (safe_cyclic (by omega)))) (mframe _ _ _ _) cm bm rm

end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.pivot_values
#print axioms DFour.Odd.Vis.iframe
#print axioms DFour.Odd.Vis.mframe
#print axioms DFour.Odd.Vis.evaluated
