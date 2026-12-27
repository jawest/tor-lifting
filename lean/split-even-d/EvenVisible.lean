import D6Visible
import Mathlib.Algebra.GeomSum

/-! The exponent is e+1, so the surface is split D_(2e+4). -/
namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

def minus (e : ℕ) (y z : k⟦X⟧) := y-z^(e+1)
def plus (e : ℕ) (y z : k⟦X⟧) := y+z^(e+1)
def eqn (e : ℕ) (x y z : k⟦X⟧) := x^2-z*minus e y z*plus e y z
def Arc (e : ℕ) (n : ℕ) (x y z : k⟦X⟧) :=
  ∃ q Y Z, X^n ∣ q-x ∧ X^n ∣ Y-y ∧ X^n ∣ Z-z ∧ eqn e q Y Z=0
def At (e : ℕ) (n m : ℕ) (x y z : k⟦X⟧) :=
  ∃ q Y Z, X^n ∣ q-x ∧ X^n ∣ Y-y ∧ X^n ∣ Z-z ∧ X^m ∣ eqn e q Y Z

variable [NeZero (2:k)]

theorem adjustY (oz : DJet.Val z a) (oy : DJet.Val y b) (bn : b<n)
    (near : X^(n+(a+b)) ∣ eqn e x y z) : Arc e n x y z := by
  obtain ⟨u,h⟩ := (scale oz _).mpr (dvd_trans (pow_dvd_pow _ (by omega : a≤n+(a+b))) near)
  rw [h,show n+(a+b)=a+(n+b) by omega,cancel oz] at near
  obtain ⟨Y,d,eq⟩ := patch oy bn near
  refine ⟨x,Y,z,by simp,d,by simp,?_⟩
  unfold eqn minus plus at h ⊢
  linear_combination h-z*eq

theorem adjustZ (ou : DJet.Val (minus e y z) b) (ov : DJet.Val (plus e y z) c)
    (dz : X^b ∣ z) (bn : b<n) (hi : X^(b+1) ∣ z^(e+1))
    (near : X^(n+(b+c)) ∣ eqn e x y z) : Arc e n x y z := by
  have oy : DJet.Val y b := ou.close (by omega : b<b+1) (by simpa [minus] using hi)
  obtain ⟨u,h⟩ := (scale (ou.mul ov) _).mpr
    (dvd_trans (pow_dvd_pow _ (by omega : b+c≤n+(b+c))) near)
  rw [h,add_comm n (b+c),cancel (ou.mul ov)] at near
  let Z := z+u
  have dd : X^n ∣ Z-z := by simpa [Z] using near
  have dz' := dvd_add dz (dvd_trans (pow_dvd_pow _ bn.le) near)
  have p : X^b ∣ Z^(e+1)+z^(e+1) := dvd_add
    (dvd_trans dz' (dvd_pow_self _ (Nat.succ_ne_zero e)))
    (dvd_trans dz (dvd_pow_self _ (Nat.succ_ne_zero e)))
  have t : X^(n+b) ∣ (Z^(e+1))^2-(z^(e+1))^2 := by
    rw [show (Z^(e+1))^2-(z^(e+1))^2=(Z^(e+1)-z^(e+1))*(Z^(e+1)+z^(e+1)) by ring,pow_add]
    exact mul_dvd_mul (dvd_trans dd (sub_dvd_pow_sub_pow Z z _)) p
  obtain ⟨Y,d,eq⟩ := patch oy bn t
  refine ⟨x,Y,Z,by simp,d,dd,?_⟩
  unfold eqn minus plus at h ⊢
  unfold Z at eq ⊢
  linear_combination h-(z+u)*eq

end
end DFour.EvenSplit

namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}


theorem near_bound (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus e y z) b) (ov : DJet.Val (plus e y z) c)
    (near : X^(n+j) ∣ eqn e x y z) :
    (j=l → a+b+c=j+j) ∧ (j<l → j+j<a+b+c) := by
  by_cases e : l+l=a+b+c
  · omega
  have d := (mismatch ox ((oz.mul ou).mul ov) e).dvd.mp near
  omega

variable [NeZero (2:k)]

theorem fix (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus e y z) b) (ov : DJet.Val (plus e y z) c)
    (capj : j=capDepth l a b c) (near : X^(n+j) ∣ eqn e x y z) :
    Arc e n x y z := by
  unfold capDepth at capj
  by_cases jl : j=l
  · obtain ⟨u,hu,hx⟩ := ox
    rw [jl] at near
    obtain ⟨q,d,h⟩ := DJet.correct (g:=-(z*minus e y z*plus e y z)) ln u hu hx
      (by rwa [←sub_eq_add_neg])
    exact ⟨q,y,z,d,by simp,by simp,by rw [eqn,sub_eq_add_neg];exact h⟩
  have t := (near_bound ox ln oz ou ov near).2 (by omega)
  have hh : half (minus e y z) (plus e y z)=y := by
    calc
      _ = half y y := by unfold half minus plus;ring
      _ = y := diag y
  rcases (show j=a+b ∨ j=a+c ∨ j=b+c by omega) with h|h|h
  · have oy := AllVisible.half_low ou ov (by omega)
    rw [hh] at oy
    exact adjustY oz oy (by omega) (by rwa [←h])
  · have oy := AllVisible.half_low ov ou (by omega)
    rw [show half (plus e y z) (minus e y z)=half (minus e y z) (plus e y z) by unfold half;rw [add_comm],hh] at oy
    exact adjustY oz oy (by omega) (by rwa [←h])
  exact adjustZ ou ov (oz.dvd.mpr (by omega)) (by omega)
    (dvd_trans (oz.dvd.mpr (by omega : b+1≤a)) (dvd_pow_self _ (Nat.succ_ne_zero e))) (by rwa [←h])

end
end DFour.EvenSplit

namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

theorem stable {q Y Z : k⟦X⟧}
    (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus e y z) b) (ov : DJet.Val (plus e y z) c)
    (depth : m≤capDepth l a b c)
    (dx : X^n ∣ q-x) (dy : X^n ∣ Y-y) (dz : X^n ∣ Z-z) :
    X^(n+m) ∣ eqn e q Y Z-eqn e x y z := by
  unfold capDepth at depth
  have dt : X^n ∣ Z^(e+1)-z^(e+1) := dvd_trans dz (sub_dvd_pow_sub_pow _ _ _)
  have du : X^n ∣ minus e Y Z-minus e y z := by
    rw [minus,minus,sub_sub_sub_comm];exact dvd_sub dy dt
  have dv : X^n ∣ plus e Y Z-plus e y z := by
    rw [plus,plus,add_sub_add_comm];exact dvd_add dy dt
  have prod := adjust_prod (m:=m) (by omega) ((oz.mul ou).dvd.mpr (by omega))
    ((oz.mul ov).dvd.mpr (by omega)) ((ou.mul ov).dvd.mpr (by omega)) dz du dv
  rw [eqn,eqn,sub_sub_sub_comm]
  apply dvd_sub _ prod
  rw [show q^2-x^2=(q-x)*((q-x)+x+x) by ring,pow_add]
  have ox' : X^m ∣ x := ox.dvd.mpr (by omega)
  exact mul_dvd_mul dx (dvd_add (dvd_add (dvd_trans (pow_dvd_pow _ (by omega)) dx) ox') ox')

theorem stop (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus e y z) b) (ov : DJet.Val (plus e y z) c)
    (bad : j<capDepth l a b c) (val : DJet.Val (eqn e x y z) (n+j)) :
    ¬ Arc e n x y z ∧ ∀ m, At e n m x y z ↔ m≤n+j := by
  have block : ¬ At e n (n+(j+1)) x y z := by
    rintro ⟨q,Y,Z,dx,dy,dz,h⟩
    have eq := stable ox ln oz ou ov (m:=j+1) bad dx dy dz
    have t := val.dvd.mp (show X^(n+(j+1)) ∣ eqn e x y z by simpa using dvd_sub h eq)
    omega
  constructor
  · rintro ⟨q,Y,Z,dx,dy,dz,h⟩
    exact block ⟨q,Y,Z,dx,dy,dz,by rw [h];exact dvd_zero _⟩
  intro m
  constructor
  · rintro ⟨q,Y,Z,dx,dy,dz,h⟩
    by_contra bad'
    exact block ⟨q,Y,Z,dx,dy,dz,dvd_trans (pow_dvd_pow _ (show n+(j+1)≤m by omega)) h⟩
  exact fun h => ⟨x,y,z,by simp,by simp,by simp,val.dvd.mpr h⟩

end
end DFour.EvenSplit

namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

theorem lengths (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus e y z) b) (ov : DJet.Val (plus e y z) c)
    (dta : Data n x z (minus e y z) (plus e y z) r s t i)
    (depth : j≤capDepth l a b c) (near : X^(n+j) ∣ eqn e x y z)
    (state : j=capDepth l a b c ∨ DJet.Val (eqn e x y z) (n+j)) :
    r=min a j ∧ s=min b j ∧ t=min c j ∧ j+i≤r+s := by
  have good : (a≤j ∨ b+c=j) ∧ (b≤j ∨ a+c=j) ∧ (c≤j ∨ a+b=j) ∨
      DJet.Val (eqn e x y z) (n+j) := by
    rcases state with e|h
    · left
      have := (near_bound ox ln oz ou ov near).1
      unfold capDepth at e
      omega
    exact Or.inr h
  unfold capDepth at depth
  have p : eqn e x y z=x^2-z*(minus e y z*plus e y z) := by unfold eqn;ring
  have q : eqn e x y z=x^2-minus e y z*(z*plus e y z) := by unfold eqn;ring
  have h : eqn e x y z=x^2-plus e y z*(z*minus e y z) := by unfold eqn;ring
  have er := length_at (j:=j) ox ln oz (ou.mul ov) (by omega) (by rw [←p];exact near)
    (by rw [←p];tauto) (Dispatch.len_iff.mp dta.1.1)
  have es := length_at (j:=j) ox ln ou (oz.mul ov) (by omega) (by rw [←q];exact near)
    (by rw [←q];tauto) (Dispatch.len_iff.mp dta.1.2.1)
  have et := length_at (j:=j) ox ln ov (oz.mul ou) (by omega) (by rw [←h];exact near)
    (by rw [←h];tauto) (Dispatch.len_iff.mp dta.1.2.2)
  exact ⟨er,es,et,image_upper ox ln oz ou (by omega) (by omega) near dta er es⟩

theorem center (hn : 0<n) (oz : DJet.Val z a) (ou : DJet.Val (minus e y z) b)
    (ov : DJet.Val (plus e y z) c) :
    Dispatch.Center (cut n y) (cut n z) ↔ 0<a ∧ 0<b ∧ 0<c := by
  rw [Dispatch.Center,mod_div (DJet.Val.power 1) hn,mod_div (DJet.Val.power 1) hn]
  constructor
  · rintro ⟨p,q⟩
    have q2 : X^1 ∣ z^(e+1) := dvd_trans q (dvd_pow_self _ (Nat.succ_ne_zero e))
    exact ⟨oz.dvd.mp q,ou.dvd.mp (dvd_sub p q2),ov.dvd.mp (dvd_add p q2)⟩
  rintro ⟨p,q,_⟩
  have h := oz.dvd.mpr (show 1≤a from p)
  have t : X^1 ∣ z^(e+1) := dvd_trans h (dvd_pow_self _ (Nat.succ_ne_zero e))
  exact ⟨by simpa [minus] using dvd_add (ou.dvd.mpr (show 1≤b from q)) t,h⟩

variable [NeZero (2:k)]

theorem pair_positive (oz : DJet.Val z a) (ou : DJet.Val (minus e y z) b)
    (ov : DJet.Val (plus e y z) c) (ab : 0<a+b) (ac : 0<a+c) (bc : 0<b+c) :
    0<a ∧ 0<b ∧ 0<c := by
  have pos : 0<a := by
    by_contra hp
    have p := ou.dvd.mpr (by omega : 1≤b)
    have q := ov.dvd.mpr (by omega : 1≤c)
    have u : X^1 ∣ (2:k⟦X⟧)*z^(e+1) := by
      rw [show (2:k⟦X⟧)*z^(e+1)=plus e y z-minus e y z by unfold minus plus;ring]
      exact dvd_sub q p
    have unit : IsUnit (2:k⟦X⟧) := by
      rw [isUnit_iff_constantCoeff,show (2:k⟦X⟧)=1+1 by ring,map_add,map_one,one_add_one_eq_two,isUnit_iff_ne_zero]; exact NeZero.ne (2:k)
    rw [mul_comm] at u
    have v := DJet.drop_unit unit u
    have uz : IsUnit z := by
      obtain ⟨s,hs,hz⟩ := oz
      rwa [hz,show a=0 by omega,pow_zero,one_mul]
    have t : X^1 ∣ (X:k⟦X⟧)^0 := dvd_trans v (uz.pow _).dvd
    rw [(DJet.Val.power 0).dvd] at t
    omega
  have q2 : X^1 ∣ z^(e+1) := dvd_trans (oz.dvd.mpr pos) (dvd_pow_self _ (Nat.succ_ne_zero e))
  have dy : X^1 ∣ y := by
    by_cases eb : 0<b
    · simpa [minus] using dvd_add (ou.dvd.mpr (show 1≤b from eb)) q2
    simpa [plus] using dvd_sub (ov.dvd.mpr (by omega : 1≤c)) q2
  exact ⟨pos,ou.dvd.mp (dvd_sub dy q2),ov.dvd.mp (dvd_add dy q2)⟩

end
end DFour.EvenSplit

namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

def Answer (e n : ℕ) (x y z : k⟦X⟧) (r s t i : ℕ) :=
  (Arc e n x y z ↔ Accept n y z r s t i) ∧
    ∀ m, At e n m x y z ↔ m≤n+(r+s-i) ∨ Accept n y z r s t i

variable [NeZero (2:k)]

theorem finite_orders (ox : DJet.Val x l) (ln : l<n) (oz : DJet.Val z a)
    (ou : DJet.Val (minus e y z) b) (ov : DJet.Val (plus e y z) c)
    (jet : X^n ∣ eqn e x y z) (dta : Data n x z (minus e y z) (plus e y z) r s t i) :
    Answer e n x y z r s t i := by
  let m := capDepth l a b c
  have ml : m≤l := min_le_left _ _
  have cent := center (by omega : 0<n) oz ou ov
  by_cases g : X^(n+m) ∣ eqn e x y z
  · obtain ⟨er,es,et,hi⟩ := lengths ox ln oz ou ov dta (j:=m) le_rfl g (Or.inl rfl)
    obtain ⟨matchl,high⟩ := near_bound ox ln oz ou ov g
    have sum := sum_good (show m=capDepth l a b c from rfl) matchl high
    have acc : Accept n y z r s t i := by
      rw [Accept,cent]
      by_cases z0 : 0<a ∧ 0<b ∧ 0<c
      · right
        have pm : 0<m := by unfold m capDepth at *;omega
        omega
      exact Or.inl z0
    have lift := fix ox ln oz ou ov rfl g
    refine ⟨iff_of_true lift acc,fun k => iff_of_true ?_ (Or.inr acc)⟩
    obtain ⟨q,Y,Z,dq,dY,dZ,eq⟩ := lift
    exact ⟨q,Y,Z,dq,dY,dZ,by rw [eq];exact dvd_zero _⟩
  obtain ⟨h,hm,v⟩ := DJet.truncated g
  have nh := v.dvd.mp jet
  let j := h-n
  have val : DJet.Val (eqn e x y z) (n+j) := by rwa [show n+j=h by unfold j;omega]
  have jm : j<m := by unfold j;omega
  have jl := jm.trans_le ml
  have near := val.dvd.mpr (le_refl (n+j))
  obtain ⟨er,es,et,hi⟩ := lengths ox ln oz ou ov dta jm.le near (Or.inr val)
  have bound := image_lower ox val jl.le (oz.dvd.mpr (by omega : r≤a))
    (ou.dvd.mpr (by omega : s≤b)) (by omega) (by omega) ((dta.2 i).mpr le_rfl)
  have eq : r+s-i=j := by omega
  have high := (near_bound ox ln oz ou ov near).2 jl
  have pos := pair_positive oz ou ov (by unfold m capDepth at jm;omega)
    (by unfold m capDepth at jm;omega) (by unfold m capDepth at jm;omega)
  have reject : ¬ Accept n y z r s t i := by
    rw [Accept,cent,eq]
    rintro (neg|⟨u,v⟩)
    · exact neg pos
    have := sum_bad jm high pos.1 pos.2.1 pos.2.2 (by omega)
    omega
  obtain ⟨fail,reach⟩ := stop ox ln oz ou ov jm val
  exact ⟨iff_of_false fail reject,fun k => by rw [or_iff_left reject,eq,reach]⟩

end
end DFour.EvenSplit

namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

variable [NeZero (2:k)]

omit [NeZero (2:k)] in
theorem reps (n : ℕ) (y z : k⟦X⟧) :
    ∃ Y Z a b c, cut n y=cut n Y ∧ cut n z=cut n Z ∧
      DJet.Val Z a ∧ DJet.Val (minus e Y Z) b ∧ DJet.Val (plus e Y Z) c := by
  obtain ⟨a,Z,oz,_,ez⟩ := Boundary.exists_ord n z
  obtain ⟨b,U,ou,_,eu⟩ := Boundary.exists_ord n (minus e y Z)
  let Y := U + Z^(e+1)
  have ey : cut n y=cut n Y := by
    unfold Y
    rw [map_add,←eu,←map_add,minus,sub_add_cancel]
  have ov : DJet.Val (minus e Y Z) b := by simpa [minus,Y] using ou
  by_cases hv : plus e Y Z=0
  · let c := n+b+1
    let Y' : k⟦X⟧ := Y+X^c
    have touch : cut n Y=cut n Y' := by
      have t := (null_iff _).mpr ((DJet.Val.power (k:=k) c).dvd.mpr (by unfold c;omega : n≤c))
      simp only [Y',map_add,t,add_zero]
    refine ⟨Y',Z,a,b,c,ey.trans touch,ez,oz,ov.close (by unfold c;omega : b<c) ?_,?_⟩
    · rw [show minus e Y' Z-minus e Y Z=X^c by unfold minus Y';ring]
    rw [show plus e Y' Z=plus e Y Z+X^c by unfold plus Y';ring,hv,zero_add]
    exact DJet.Val.power _
  obtain ⟨c,w⟩ := DJet.finite_val hv
  exact ⟨Y,Z,a,b,c,ey,ez,oz,ov,w⟩

theorem detector (visible : ¬ X^n ∣ x)
    (jet : X^n ∣ eqn e x y z) (dta : Data n x z (minus e y z) (plus e y z) r s t i) :
    Answer e n x y z r s t i := by
  obtain ⟨l,ln,ox⟩ := DJet.truncated visible
  obtain ⟨Y,Z,a,b,c,ey,ez,oz,ou,ov⟩ := reps (e:=e) n y z
  have eu : cut n (minus e y z)=cut n (minus e Y Z) := by
    simp only [minus,map_sub,map_pow,ey,ez]
  have ev : cut n (plus e y z)=cut n (plus e Y Z) := by
    simp only [plus,map_add,map_pow,ey,ez]
  have eg : cut n (eqn e x y z)=cut n (eqn e x Y Z) := by
    simp only [eqn,map_sub,map_mul,ez,eu,ev]
  rw [←null_iff,eg,null_iff] at jet
  unfold Data ImageTest at dta
  rw [ez,eu,ev] at dta
  have go := finite_orders ox ln oz ou ov jet dta
  have rep {u v : k⟦X⟧} (e : cut n u=cut n v) (w : k⟦X⟧) :
      X^n ∣ w-u ↔ X^n ∣ w-v := by rw [←null_iff,map_sub,e,←map_sub,null_iff]
  simpa only [Answer,Arc,At,Accept,ey,ez,rep ey,rep ez] using go

end
end DFour.EvenSplit


#print axioms DFour.EvenSplit.adjustY
#print axioms DFour.EvenSplit.adjustZ
#print axioms DFour.EvenSplit.near_bound
#print axioms DFour.EvenSplit.fix
#print axioms DFour.EvenSplit.stable
#print axioms DFour.EvenSplit.stop
#print axioms DFour.EvenSplit.lengths
#print axioms DFour.EvenSplit.center
#print axioms DFour.EvenSplit.pair_positive
#print axioms DFour.EvenSplit.finite_orders
#print axioms DFour.EvenSplit.reps
#print axioms DFour.EvenSplit.detector
