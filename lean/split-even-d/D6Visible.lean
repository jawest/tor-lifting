import D4All

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

/-- A divided differential yields a boundary multiple of every cycle. -/
theorem upper (g : DJet.Val (x^2-u*v) (n+j)) :
    Short (cut n x) (cut n u) (cut n v) (cut n (X^j)) := by
  rw [short_iff]
  rintro ⟨P,Q⟩ h
  have onto : Function.Surjective (cut (k:=k) n) := Ideal.Quotient.mk_surjective
  obtain ⟨p,rfl⟩ := onto P
  obtain ⟨q,rfl⟩ := onto Q
  have f : X^n ∣ x*p-v*q := by
    rw [←null_iff,map_sub,map_mul,map_mul]
    have h1 : cut n x * cut n p + -(cut n v)*cut n q=0 := congrArg Prod.fst h
    linear_combination h1
  have t : X^n ∣ x*q-u*p := by
    rw [←null_iff,map_sub,map_mul,map_mul]
    have h2 : -(cut n u)*cut n p + cut n x * cut n q=0 := congrArg Prod.snd h
    linear_combination h2
  obtain ⟨A,hA⟩ := f
  obtain ⟨B,hB⟩ := t
  obtain ⟨U,hU,hg⟩ := g
  rw [pow_add] at hg
  have h1 : x*A + v*B = U*(X^j*p) := by
    apply mul_left_cancel₀ (pow_ne_zero n (show (X:k⟦X⟧)≠0 from X_ne_zero))
    linear_combination -x*hA-v*hB+p*hg
  have h2 : u*A + x*B = U*(X^j*q) := by
    apply mul_left_cancel₀ (pow_ne_zero n (show (X:k⟦X⟧)≠0 from X_ne_zero))
    linear_combination -u*hA-x*hB+q*hg
  obtain ⟨R,eR⟩ := (show U ∣ (1:k⟦X⟧) from hU.dvd)
  refine ⟨(cut n (R*A),cut n (R*B)),?_⟩
  apply Prod.ext
  · change cut n x * cut n (R*A)+cut n v * cut n (R*B)=cut n (X^j)*cut n p
    rw [←map_mul,←map_mul,←map_add,←map_mul]
    congr 1
    rw [mul_left_comm,mul_left_comm v,←mul_add,h1,←mul_assoc,mul_comm R U,←eR,one_mul]
  · change cut n u * cut n (R*A)+cut n x * cut n (R*B)=cut n (X^j)*cut n q
    rw [←map_mul,←map_mul,←map_add,←map_mul]
    congr 1
    rw [mul_left_comm,mul_left_comm x,←mul_add,h2,←mul_assoc,mul_comm R U,←eR,one_mul]

theorem length_at (ox : DJet.Val x l) (ln : l<n) (ou : DJet.Val u a)
    (ov : DJet.Val v b) (jb : j≤b)
    (g : X^(n+j) ∣ x^2-u*v) (stop : a≤j ∨ b=j ∨ DJet.Val (x^2-u*v) (n+j))
    (rd : Boundary.Reads n x u v r) : r=min a j := by
  have ra := (rd a).mp (cap ou n x v)
  have rj : r≤j := by
    rcases stop with h|e|h
    · omega
    · exact (rd j).mp ((Boundary.transpose_short _ _ _ _).mpr (e ▸ cap ov n x u))
    exact (rd j).mp (upper h)
  by_contra bad
  have t := wide ox ou ov ln.le (m:=r+1) (by omega) (by omega) (by omega)
    (dvd_trans (pow_dvd_pow _ (by omega : n+(r+1)≤n+j)) g)
  rw [Width,Nat.add_sub_cancel,rd] at t
  exact t le_rfl

end
end DFour.Six

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

/-- On a rejected jet, the image of a fixed arrow cannot be smaller
than the bound supplied by the two endpoint lengths. -/
theorem image_lower (ox : DJet.Val x l)
    (g : DJet.Val (AllVisible.residual x u v w) (n+j)) (jl : j≤l)
    (du : X^r ∣ u) (dv : X^s ∣ v) (rj : r≤j) (sj : s≤j)
    (kill : ImageTest n i x u v w) : r+s ≤ j+i := by
  by_contra bad
  obtain ⟨A,hA⟩ := ox.dvd.mpr (by omega : r≤l)
  obtain ⟨B,hB⟩ := du
  let G := x*A-v*w*B
  have eq : AllVisible.residual x u v w=X^r*G := by unfold G AllVisible.residual;rw [hA,hB];ring
  have ng : X^n ∣ G := (cancel (DJet.Val.power r) G n).mp (by
    rw [←eq];exact dvd_trans (pow_dvd_pow _ (by omega)) (g.dvd.mpr le_rfl))
  have p : cut n x * cut n A-cut n v * cut n w * cut n B=0 := by
    rw [←map_mul,←map_mul,←map_mul,←map_sub,null_iff];exact ng
  have cyc : d (cut n x) (cut n u) (cut n v*cut n w) (cut n A,cut n B)=0 := by
    apply Prod.ext
    · change cut n x*cut n A + -(cut n v*cut n w)*cut n B=0
      linear_combination p
    · change -cut n u*cut n A+cut n x*cut n B=0
      rw [hA,hB,map_mul,map_mul];ring
  rw [ImageTest,Invisible,killed] at kill
  obtain ⟨⟨P,Q⟩,e⟩ := kill _ cyc
  have surj : Function.Surjective (cut (k:=k) n) := Ideal.Quotient.mk_surjective
  obtain ⟨p₁,rfl⟩ := surj P
  obtain ⟨p₂,rfl⟩ := surj Q
  have b1 : X^n ∣ x*p₁+u*w*p₂-X^i*(w*B) := by
    have e1 : cut n x*cut n p₁+cut n u*cut n w*cut n p₂=
      cut n (X^i)*(0*cut n A+cut n w*cut n B) := congrArg Prod.fst e
    rw [←null_iff,map_sub,sub_eq_zero]
    simpa only [map_add,map_mul,zero_mul,zero_add] using e1
  have b2 : X^n ∣ v*p₁+x*p₂-X^i*A := by
    have e2 : cut n v*cut n p₁+cut n x*cut n p₂=
      cut n (X^i)*(1*cut n A+0*cut n B) := congrArg Prod.snd e
    rw [←null_iff,map_sub,sub_eq_zero]
    simpa only [map_add,map_mul,one_mul,zero_mul,add_zero] using e2
  have tx : X^s ∣ x := ox.dvd.mpr (by omega)
  have bound : X^(n+s) ∣ G*(X^i-X^r*p₂) := by
    rw [show G*(X^i-X^r*p₂)=
      v*(x*p₁+u*w*p₂-X^i*(w*B))-x*(v*p₁+x*p₂-X^i*A) by
        unfold G;rw [hA,hB];ring,add_comm n s,pow_add]
    exact dvd_sub (mul_dvd_mul dv b1) (mul_dvd_mul tx b2)
  have unit : DJet.Val (X^i-X^r*p₂) i := by
    apply (DJet.Val.power i).close (by omega : i<r)
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact dvd_mul_right _ _
  have target : X^(n+s-i) ∣ G := (cancel unit G _).mp (by
    rwa [Nat.add_sub_of_le (by omega),mul_comm])
  have h : X^(n+j+1) ∣ AllVisible.residual x u v w := by
    rw [eq]
    apply dvd_trans (pow_dvd_pow _ (show n+j+1≤r+(n+s-i) by omega))
    rw [pow_add];exact mul_dvd_mul (dvd_refl _) target
  have := g.dvd.mp h
  omega

end
end DFour.Six

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

def Data (n : ℕ) (x u v w : k⟦X⟧) (r s t i : ℕ) :=
  Dispatch.Exponents (cut n x) (cut n u) (cut n v) (cut n w) r s t ∧
    ∀ m, ImageTest n m x u v w ↔ i≤m

theorem exists_data (n : ℕ) (x u v w : k⟦X⟧) :
    ∃ r s t i, Data n x u v w r s t i := by
  obtain ⟨_,_,_,⟨r,s,t,E,_,_⟩,_⟩ := Dispatch.measure (cut n x) (cut n u) (cut n v) (cut n w)
  have kill : ImageTest n r x u v w := by
    have h := (E.1 r).mpr le_rfl
    intro q; rw [←map_smul,h q,map_zero]
  obtain ⟨i,hi⟩ := Deep.first (fun m => ImageTest n m x u v w) kill (by
    intro p q pq h v'
    obtain ⟨w',hw'⟩ := map_dvd (cut n) (pow_dvd_pow (X:k⟦X⟧) pq)
    rw [hw',mul_comm _ w',mul_smul,h v',smul_zero])
  exact ⟨r,s,t,i,E,hi⟩

theorem image_upper (ox : DJet.Val x l) (ln : l<n)
    (ou : DJet.Val u a) (ov : DJet.Val v b)
    (jl : j≤l) (jab : j≤a+b) (q : X^(n+j) ∣ AllVisible.residual x u v w)
    (dta : Data n x u v w r s t i) (er : r=min a j) (es : s=min b j) :
    j+i≤r+s := by
  obtain ⟨⟨hr,hs,_⟩,test⟩ := dta
  by_cases high : max a b≤j
  · have kill := (level ox ou ov ln.le high jl jab (dvd_trans
      (pow_dvd_pow _ (by omega : n+max a b≤n+j)) q)).mpr q
    have := (test _).mp kill
    omega
  have ir : i≤r := by
    apply (test _).mp
    intro p; rw [←map_smul,(hr r).mpr le_rfl p,map_zero]
  have is' : i≤s := by
    apply (test _).mp
    intro p
    exact (hs s).mpr le_rfl _
  omega

end
end DFour.Six

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

def minus (y z : k⟦X⟧) := y-z^2
def plus (y z : k⟦X⟧) := y+z^2
def eqn (x y z : k⟦X⟧) := x^2-z*minus y z*plus y z
def Arc (n : ℕ) (x y z : k⟦X⟧) :=
  ∃ q Y Z, X^n ∣ q-x ∧ X^n ∣ Y-y ∧ X^n ∣ Z-z ∧ eqn q Y Z=0
def At (n m : ℕ) (x y z : k⟦X⟧) :=
  ∃ q Y Z, X^n ∣ q-x ∧ X^n ∣ Y-y ∧ X^n ∣ Z-z ∧ X^m ∣ eqn q Y Z

variable [NeZero (2:k)]

theorem patch (oy : DJet.Val y b) (bn : b<n) (near : X^(n+b) ∣ u) :
    ∃ Y, X^n ∣ Y-y ∧ Y^2=y^2+u := by
  obtain ⟨A,hA,e⟩ := oy
  obtain ⟨q,d,h⟩ := DJet.correct (g:=-(y^2+u)) bn A hA e (by
    rw [show y^2 + -(y^2+u)= -u by ring,dvd_neg];exact near)
  exact ⟨q,d,by rw [←sub_eq_zero,sub_eq_add_neg];exact h⟩

theorem adjustY (oz : DJet.Val z a) (oy : DJet.Val y b) (bn : b<n)
    (near : X^(n+(a+b)) ∣ eqn x y z) : Arc n x y z := by
  obtain ⟨u,h⟩ := (scale oz _).mpr (dvd_trans (pow_dvd_pow _ (by omega : a≤n+(a+b))) near)
  rw [h,show n+(a+b)=a+(n+b) by omega,cancel oz] at near
  obtain ⟨Y,d,e⟩ := patch oy bn near
  refine ⟨x,Y,z,by simp,d,by simp,?_⟩
  unfold eqn minus plus at h ⊢
  linear_combination h-z*e

theorem adjustZ (ou : DJet.Val (minus y z) b) (ov : DJet.Val (plus y z) c)
    (dz : X^b ∣ z) (bn : b<n) (hi : X^(b+1) ∣ z^2)
    (near : X^(n+(b+c)) ∣ eqn x y z) : Arc n x y z := by
  have oy : DJet.Val y b := ou.close (by omega : b<b+1) (by simpa [minus] using hi)
  obtain ⟨u,h⟩ := (scale (ou.mul ov) _).mpr
    (dvd_trans (pow_dvd_pow _ (by omega : b+c≤n+(b+c))) near)
  rw [h,add_comm n (b+c),cancel (ou.mul ov)] at near
  let Z := z+u
  have dd : X^n ∣ Z-z := by simpa [Z] using near
  have p : X^b ∣ Z+z := dvd_add (dvd_add dz (dvd_trans (pow_dvd_pow _ bn.le) near)) dz
  have t : X^(n+b) ∣ Z^4-z^4 := by
    rw [show Z^4-z^4=(Z-z)*(Z+z)*(Z^2+z^2) by ring,pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul dd p) _
  obtain ⟨Y,d,e⟩ := patch oy bn t
  refine ⟨x,Y,Z,by simp,d,dd,?_⟩
  unfold eqn minus plus at h ⊢
  unfold Z at e ⊢
  linear_combination h-(z+u)*e

end
end DFour.Six

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

def capDepth (l a b c : ℕ) := min l (min (a+b) (min (a+c) (b+c)))

theorem near_bound (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus y z) b) (ov : DJet.Val (plus y z) c)
    (near : X^(n+j) ∣ eqn x y z) :
    (j=l → a+b+c=j+j) ∧ (j<l → j+j<a+b+c) := by
  by_cases e : l+l=a+b+c
  · omega
  have d := (mismatch ox ((oz.mul ou).mul ov) e).dvd.mp near
  omega

variable [NeZero (2:k)]

theorem fix (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus y z) b) (ov : DJet.Val (plus y z) c)
    (capj : j=capDepth l a b c) (near : X^(n+j) ∣ eqn x y z) :
    Arc n x y z := by
  unfold capDepth at capj
  by_cases jl : j=l
  · obtain ⟨u,hu,hx⟩ := ox
    rw [jl] at near
    obtain ⟨q,d,h⟩ := DJet.correct (g:=-(z*minus y z*plus y z)) ln u hu hx
      (by rwa [←sub_eq_add_neg])
    exact ⟨q,y,z,d,by simp,by simp,by rw [eqn,sub_eq_add_neg];exact h⟩
  have t := (near_bound ox ln oz ou ov near).2 (by omega)
  have hh : half (minus y z) (plus y z)=y := by
    calc
      _ = half y y := by unfold half minus plus;ring
      _ = y := diag y
  rcases (show j=a+b ∨ j=a+c ∨ j=b+c by omega) with h|h|h
  · have oy := AllVisible.half_low ou ov (by omega)
    rw [hh] at oy
    exact adjustY oz oy (by omega) (by rwa [←h])
  · have oy := AllVisible.half_low ov ou (by omega)
    rw [show half (plus y z) (minus y z)=half (minus y z) (plus y z) by unfold half;rw [add_comm],hh] at oy
    exact adjustY oz oy (by omega) (by rwa [←h])
  exact adjustZ ou ov (oz.dvd.mpr (by omega)) (by omega)
    (by rw [sq,(oz.mul oz).dvd];omega) (by rwa [←h])

end
end DFour.Six

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

theorem adjust_prod {U V W : k⟦X⟧} (mn : m≤n)
    (uv : X^m ∣ u*v) (uw : X^m ∣ u*w) (vw : X^m ∣ v*w)
    (dU : X^n ∣ U-u) (dV : X^n ∣ V-v) (dW : X^n ∣ W-w) :
    X^(n+m) ∣ U*V*W-u*v*w := by
  have change {a b c : k⟦X⟧} (d : X^n ∣ b-a) (ac : X^m ∣ a*c) : X^m ∣ b*c := by
    rw [show b*c=(b-a)*c+a*c by ring]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ mn) d) _) ac
  have uV : X^m ∣ U*V := by
    rw [mul_comm];apply change dV
    rw [mul_comm];exact change dU uv
  rw [show U*V*W-u*v*w=(U-u)*(v*w)+(V-v)*(U*w)+(W-w)*(U*V) by ring,pow_add]
  exact dvd_add (dvd_add (mul_dvd_mul dU vw) (mul_dvd_mul dV (change dU uw))) (mul_dvd_mul dW uV)

theorem stable {q Y Z : k⟦X⟧}
    (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus y z) b) (ov : DJet.Val (plus y z) c)
    (depth : m≤capDepth l a b c)
    (dx : X^n ∣ q-x) (dy : X^n ∣ Y-y) (dz : X^n ∣ Z-z) :
    X^(n+m) ∣ eqn q Y Z-eqn x y z := by
  unfold capDepth at depth
  have dt : X^n ∣ Z^2-z^2 := by
    rw [show Z^2-z^2=(Z-z)*(Z+z) by ring]
    exact dvd_mul_of_dvd_left dz _
  have du : X^n ∣ minus Y Z-minus y z := by
    rw [minus,minus,sub_sub_sub_comm];exact dvd_sub dy dt
  have dv : X^n ∣ plus Y Z-plus y z := by
    rw [plus,plus,add_sub_add_comm];exact dvd_add dy dt
  have prod := adjust_prod (m:=m) (by omega) ((oz.mul ou).dvd.mpr (by omega))
    ((oz.mul ov).dvd.mpr (by omega)) ((ou.mul ov).dvd.mpr (by omega)) dz du dv
  rw [eqn,eqn,sub_sub_sub_comm]
  apply dvd_sub _ prod
  rw [show q^2-x^2=(q-x)*((q-x)+x+x) by ring,pow_add]
  have ox' : X^m ∣ x := ox.dvd.mpr (by omega)
  exact mul_dvd_mul dx (dvd_add (dvd_add (dvd_trans (pow_dvd_pow _ (by omega)) dx) ox') ox')

theorem stop (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus y z) b) (ov : DJet.Val (plus y z) c)
    (bad : j<capDepth l a b c) (val : DJet.Val (eqn x y z) (n+j)) :
    ¬ Arc n x y z ∧ ∀ m, At n m x y z ↔ m≤n+j := by
  have block : ¬ At n (n+(j+1)) x y z := by
    rintro ⟨q,Y,Z,dx,dy,dz,h⟩
    have e := stable ox ln oz ou ov (m:=j+1) bad dx dy dz
    have t := val.dvd.mp (show X^(n+(j+1)) ∣ eqn x y z by simpa using dvd_sub h e)
    omega
  constructor
  · rintro ⟨q,Y,Z,dx,dy,dz,h⟩
    exact block ⟨q,Y,Z,dx,dy,dz,by rw [h];exact dvd_zero _⟩
  intro m
  constructor
  · rintro ⟨q,Y,Z,dx,dy,dz,h⟩
    by_contra bad'
    exact block ⟨q,Y,Z,dx,dy,dz,dvd_trans (pow_dvd_pow _ (by omega)) h⟩
  exact fun h => ⟨x,y,z,by simp,by simp,by simp,val.dvd.mpr h⟩

end
end DFour.Six

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

theorem lengths (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus y z) b) (ov : DJet.Val (plus y z) c)
    (dta : Data n x z (minus y z) (plus y z) r s t i)
    (depth : j≤capDepth l a b c) (near : X^(n+j) ∣ eqn x y z)
    (state : j=capDepth l a b c ∨ DJet.Val (eqn x y z) (n+j)) :
    r=min a j ∧ s=min b j ∧ t=min c j ∧ j+i≤r+s := by
  have good : (a≤j ∨ b+c=j) ∧ (b≤j ∨ a+c=j) ∧ (c≤j ∨ a+b=j) ∨
      DJet.Val (eqn x y z) (n+j) := by
    rcases state with e|h
    · left
      have := (near_bound ox ln oz ou ov near).1
      unfold capDepth at e
      omega
    exact Or.inr h
  unfold capDepth at depth
  have p : eqn x y z=x^2-z*(minus y z*plus y z) := by unfold eqn;ring
  have q : eqn x y z=x^2-minus y z*(z*plus y z) := by unfold eqn;ring
  have h : eqn x y z=x^2-plus y z*(z*minus y z) := by unfold eqn;ring
  have er := length_at (j:=j) ox ln oz (ou.mul ov) (by omega) (by rw [←p];exact near)
    (by rw [←p];tauto) (Dispatch.len_iff.mp dta.1.1)
  have es := length_at (j:=j) ox ln ou (oz.mul ov) (by omega) (by rw [←q];exact near)
    (by rw [←q];tauto) (Dispatch.len_iff.mp dta.1.2.1)
  have et := length_at (j:=j) ox ln ov (oz.mul ou) (by omega) (by rw [←h];exact near)
    (by rw [←h];tauto) (Dispatch.len_iff.mp dta.1.2.2)
  exact ⟨er,es,et,image_upper ox ln oz ou (by omega) (by omega) near dta er es⟩

theorem center (hn : 0<n) (oz : DJet.Val z a) (ou : DJet.Val (minus y z) b)
    (ov : DJet.Val (plus y z) c) :
    Dispatch.Center (cut n y) (cut n z) ↔ 0<a ∧ 0<b ∧ 0<c := by
  rw [Dispatch.Center,mod_div (DJet.Val.power 1) hn,mod_div (DJet.Val.power 1) hn]
  constructor
  · rintro ⟨p,q⟩
    have q2 : X^1 ∣ z^2 := by rw [sq];exact dvd_mul_of_dvd_left q _
    exact ⟨oz.dvd.mp q,ou.dvd.mp (dvd_sub p q2),ov.dvd.mp (dvd_add p q2)⟩
  rintro ⟨p,q,_⟩
  have h := oz.dvd.mpr (show 1≤a from p)
  have t : X^1 ∣ z^2 := by rw [sq];exact dvd_mul_of_dvd_left h _
  exact ⟨by simpa [minus] using dvd_add (ou.dvd.mpr (show 1≤b from q)) t,h⟩

variable [NeZero (2:k)]

theorem pair_positive (oz : DJet.Val z a) (ou : DJet.Val (minus y z) b)
    (ov : DJet.Val (plus y z) c) (ab : 0<a+b) (ac : 0<a+c) (bc : 0<b+c) :
    0<a ∧ 0<b ∧ 0<c := by
  have pos : 0<a := by
    by_contra e
    have p := ou.dvd.mpr (by omega : 1≤b)
    have q := ov.dvd.mpr (by omega : 1≤c)
    have u : X^1 ∣ (2:k⟦X⟧)*z^2 := by
      rw [show (2:k⟦X⟧)*z^2=plus y z-minus y z by unfold minus plus;ring]
      exact dvd_sub q p
    have unit : IsUnit (2:k⟦X⟧) := by
      rw [isUnit_iff_constantCoeff,show (2:k⟦X⟧)=1+1 by ring,map_add,map_one,one_add_one_eq_two,isUnit_iff_ne_zero]; exact NeZero.ne (2:k)
    rw [mul_comm] at u
    have v := DJet.drop_unit unit u
    rw [sq,(oz.mul oz).dvd] at v
    omega
  have q2 : X^1 ∣ z^2 := by rw [sq,(oz.mul oz).dvd];omega
  have dy : X^1 ∣ y := by
    by_cases eb : 0<b
    · simpa [minus] using dvd_add (ou.dvd.mpr (show 1≤b from eb)) q2
    simpa [plus] using dvd_sub (ov.dvd.mpr (by omega : 1≤c)) q2
  exact ⟨pos,ou.dvd.mp (dvd_sub dy q2),ov.dvd.mp (dvd_add dy q2)⟩

end
end DFour.Six

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

def Accept (n : ℕ) (y z : k⟦X⟧) (r s t i : ℕ) :=
  ¬Dispatch.Center (cut n y) (cut n z) ∨ 0<r ∧ r+s+t≤2*(r+s-i)

def Answer (n : ℕ) (x y z : k⟦X⟧) (r s t i : ℕ) :=
  (Arc n x y z ↔ Accept n y z r s t i) ∧
    ∀ m, At n m x y z ↔ m≤n+(r+s-i) ∨ Accept n y z r s t i

theorem sum_good (dep : j=capDepth l a b c)
    (matched : j=l → a+b+c=j+j) (high : j<l → j+j<a+b+c) :
    min a j+min b j+min c j=j+j := by
  unfold capDepth at dep
  omega

theorem sum_bad (dep : j<capDepth l a b c)
    (high : j+j<a+b+c) (pa : 0<a) (pb : 0<b) (pc : 0<c) (pj : 0<j) :
    j+j<min a j+min b j+min c j := by
  unfold capDepth at dep
  omega

variable [NeZero (2:k)]

theorem finite_orders (ox : DJet.Val x l) (ln : l<n) (oz : DJet.Val z a)
    (ou : DJet.Val (minus y z) b) (ov : DJet.Val (plus y z) c)
    (jet : X^n ∣ eqn x y z) (dta : Data n x z (minus y z) (plus y z) r s t i) :
    Answer n x y z r s t i := by
  let m := capDepth l a b c
  have ml : m≤l := min_le_left _ _
  have cent := center (by omega : 0<n) oz ou ov
  by_cases g : X^(n+m) ∣ eqn x y z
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
  have val : DJet.Val (eqn x y z) (n+j) := by rwa [show n+j=h by unfold j;omega]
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
end DFour.Six

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

variable [NeZero (2:k)]

omit [NeZero (2:k)] in
theorem reps (n : ℕ) (y z : k⟦X⟧) :
    ∃ Y Z a b c, cut n y=cut n Y ∧ cut n z=cut n Z ∧
      DJet.Val Z a ∧ DJet.Val (minus Y Z) b ∧ DJet.Val (plus Y Z) c := by
  obtain ⟨a,Z,oz,_,ez⟩ := Boundary.exists_ord n z
  obtain ⟨b,U,ou,_,eu⟩ := Boundary.exists_ord n (minus y Z)
  let Y := U + Z^2
  have ey : cut n y=cut n Y := by
    unfold Y
    rw [map_add,←eu,←map_add,minus,sub_add_cancel]
  have ov : DJet.Val (minus Y Z) b := by simpa [minus,Y] using ou
  by_cases hv : plus Y Z=0
  · let c := n+b+1
    let Y' : k⟦X⟧ := Y+X^c
    have touch : cut n Y=cut n Y' := by
      have t := (null_iff _).mpr ((DJet.Val.power (k:=k) c).dvd.mpr (by unfold c;omega : n≤c))
      simp only [Y',map_add,t,add_zero]
    refine ⟨Y',Z,a,b,c,ey.trans touch,ez,oz,ov.close (by unfold c;omega : b<c) ?_,?_⟩
    · rw [show minus Y' Z-minus Y Z=X^c by unfold minus Y';ring]
    rw [show plus Y' Z=plus Y Z+X^c by unfold plus Y';ring,hv,zero_add]
    exact DJet.Val.power _
  obtain ⟨c,w⟩ := DJet.finite_val hv
  exact ⟨Y,Z,a,b,c,ey,ez,oz,ov,w⟩

theorem detector (visible : ¬ X^n ∣ x)
    (jet : X^n ∣ eqn x y z) (dta : Data n x z (minus y z) (plus y z) r s t i) :
    Answer n x y z r s t i := by
  obtain ⟨l,ln,ox⟩ := DJet.truncated visible
  obtain ⟨Y,Z,a,b,c,ey,ez,oz,ou,ov⟩ := reps n y z
  have eu : cut n (minus y z)=cut n (minus Y Z) := by
    simp only [minus,map_sub,map_pow,ey,ez]
  have ev : cut n (plus y z)=cut n (plus Y Z) := by
    simp only [plus,map_add,map_pow,ey,ez]
  have eg : cut n (eqn x y z)=cut n (eqn x Y Z) := by
    simp only [eqn,map_sub,map_mul,ez,eu,ev]
  rw [←null_iff,eg,null_iff] at jet
  unfold Data ImageTest at dta
  rw [ez,eu,ev] at dta
  have go := finite_orders ox ln oz ou ov jet dta
  have rep {u v : k⟦X⟧} (e : cut n u=cut n v) (w : k⟦X⟧) :
      X^n ∣ w-u ↔ X^n ∣ w-v := by rw [←null_iff,map_sub,e,←map_sub,null_iff]
  simpa only [Answer,Arc,At,Accept,ey,ez,rep ey,rep ez] using go

end
end DFour.Six

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

/-- A signed length-four failure of the D4 numerical score in characteristic three. -/
theorem signed (k : Type*) [Field k] [NeZero (2:k)] [CharP k 3] :
    let t : k⟦X⟧ := X
    let y := t^2-t^3
    let q := t^2+t^3
    let x := t^3
    eqn x y t= -t^7 ∧ DJet.Val (eqn x q t) 6 ∧
    Arc 4 x y t ∧ ¬ Arc 4 x q t ∧ (∀ m, At 4 m x q t ↔ m≤6) ∧
    Dispatch.Seen (cut 4 x) (cut 4 t) (cut 4 (minus y t)) (cut 4 (plus y t)) 1 0 3 ∧
    ¬Dispatch.Accept (cut 4 x) (cut 4 t) (cut 4 (minus y t)) (cut 4 (plus y t)) 1 0 3 := by
  intro t y q x
  have z3 : (3:k⟦X⟧)=0 := by
    have h := congrArg (C k) (show (3:k)=0 from by simpa using (CharP.cast_eq_zero k 3))
    rwa [map_ofNat,map_zero] at h
  have ox : DJet.Val x 3 := DJet.Val.power 3
  have oz : DJet.Val t 1 := by simpa [t] using (DJet.Val.power (k:=k) 1)
  have ou : DJet.Val (minus y t) 3 := by
    rw [show minus y t= -t^3 by unfold minus y;ring]
    exact ox.neg
  have ov : DJet.Val (plus y t) 2 :=
    ⟨-1-t,by rw [isUnit_iff_constantCoeff];simp [t],by unfold plus y;linear_combination t^2*z3⟩
  have ou' : DJet.Val (minus q t) 3 := by
    rw [show minus q t=t^3 by unfold minus q;ring]
    exact ox
  have ov' : DJet.Val (plus q t) 2 :=
    ⟨-1+t,by rw [isUnit_iff_constantCoeff];simp [t],by unfold plus q;linear_combination t^2*z3⟩
  have g : eqn x y t= -t^7 := by unfold eqn minus plus x y;linear_combination t^6*z3
  have bad : DJet.Val (eqn x q t) 6 :=
    ⟨-1-t,by rw [isUnit_iff_constantCoeff];simp [t],by unfold eqn minus plus x q;ring⟩
  have near : X^(4+3) ∣ eqn x y t := by rw [g,dvd_neg]
  have arc := fix ox (by decide : 3<4) oz ou ov (by decide : 3=capDepth 3 1 3 2) near
  have reject := stop ox (by decide : 3<4) oz ou' ov' (by decide : 2<capDepth 3 1 3 2) bad
  obtain ⟨r,s,u,i,dta⟩ := exists_data 4 x t (minus y t) (plus y t)
  obtain ⟨er,es,eu,_⟩ := lengths ox (by decide : 3<4) oz ou ov dta
    (by decide : 3≤capDepth 3 1 3 2) near (Or.inl rfl)
  have near' : X^(4+3) ∣ AllVisible.residual x t (plus y t) (minus y t) := by
    rw [show AllVisible.residual x t (plus y t) (minus y t)=eqn x y t by
          unfold AllVisible.residual eqn;ring]
    exact near
  have arrow : ImageTest 4 0 x t (plus y t) (minus y t) :=
    (level ox oz ov (by decide : 3≤4) (by decide : max 1 2≤3) le_rfl (by decide)
      (dvd_trans (pow_dvd_pow _ (by decide : 4+max 1 2≤4+3)) near')).mpr near'
  refine ⟨g,bad,arc,reject.1,reject.2,⟨⟨r,s,u,dta.1,by omega,by omega⟩,?_⟩,?_⟩
  · intro m
    refine iff_of_true (Or.inr (Or.inl ?_)) (Nat.zero_le _)
    intro v
    have zero := arrow v
    rw [pow_zero,map_one,one_smul] at zero
    rw [zero,smul_zero]
  have ctr : Dispatch.Center (cut 4 t) (cut 4 (minus y t)) :=
    ⟨(mod_div (DJet.Val.power 1) (by decide : 1≤4)).mpr (oz.dvd.mpr le_rfl),
      (mod_div (DJet.Val.power 1) (by decide : 1≤4)).mpr (ou.dvd.mpr (by decide))⟩
  simp [Dispatch.Accept,ctr]

end
end DFour.Six

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

def ZeroDiagram (n : ℕ) (x y z : k⟦X⟧) :=
  Dispatch.Exponents (cut n x) (cut n z) (cut n (minus y z)) (cut n (plus y z)) 0 0 0

theorem erased (ox : DJet.Val x l) (ln : l<n)
    (oz : DJet.Val z a) (ou : DJet.Val (minus y z) b) (ov : DJet.Val (plus y z) c)
    (jet : X^n ∣ eqn x y z)
    (h : 0=capDepth l a b c ∨ DJet.Val (eqn x y z) n) :
    ZeroDiagram n x y z := by
  obtain ⟨r,s,t,i,dta⟩ := exists_data n x z (minus y z) (plus y z)
  obtain ⟨er,es,et,_⟩ := lengths ox ln oz ou ov dta (Nat.zero_le _) (by simpa using jet) (by simpa using h)
  simp only [Nat.min_zero] at er es et
  subst r;subst s;subst t
  exact dta.1

theorem collision (k : Type*) [Field k] [NeZero (2:k)] :
    let t := (X:k⟦X⟧)
    ZeroDiagram 2 (1:k⟦X⟧) 0 (-1) ∧ Arc 2 (1:k⟦X⟧) 0 (-1) ∧
    ZeroDiagram 2 t t t ∧ ¬Arc 2 t t t ∧ (∀ m, At 2 m t t t ↔ m≤2) := by
  intro t
  have good : eqn (1:k⟦X⟧) 0 (-1)=0 := by unfold eqn minus plus;ring
  have o : DJet.Val (1:k⟦X⟧) 0 := ⟨1,isUnit_one,by simp⟩
  have ot : DJet.Val t 1 := by simpa [t] using (DJet.Val.power (k:=k) 1)
  have u : DJet.Val (minus t t) 1 := ⟨1-t,by rw [isUnit_iff_constantCoeff];simp [t],by unfold minus t;ring⟩
  have v : DJet.Val (plus t t) 1 := ⟨1+t,by rw [isUnit_iff_constantCoeff];simp [t],by unfold plus t;ring⟩
  have val : DJet.Val (eqn t t t) 2 :=
    ⟨1-t+t^3,by rw [isUnit_iff_constantCoeff];simp [t],by unfold eqn minus plus t;ring⟩
  have reject := stop ot (by decide : 1<2) ot u v (by decide : 0<capDepth 1 1 1 1) val
  refine ⟨?_,⟨1,0,-1,by simp,by simp,by simp,good⟩,
    erased ot (by decide) ot u v (val.dvd.mpr le_rfl) (Or.inr val),reject⟩
  exact erased (y:=(0:k⟦X⟧)) (b:=0) (c:=0) o (by decide : 0<2) o.neg (by simpa [minus] using o.neg) (by simpa [plus] using o)
    (by rw [good];exact dvd_zero _) (Or.inl (by decide))

end
end DFour.Six


#print axioms DFour.Six.upper
#print axioms DFour.Six.length_at
#print axioms DFour.Six.image_lower
#print axioms DFour.Six.exists_data
#print axioms DFour.Six.image_upper
#print axioms DFour.Six.patch
#print axioms DFour.Six.adjustY
#print axioms DFour.Six.adjustZ
#print axioms DFour.Six.near_bound
#print axioms DFour.Six.fix
#print axioms DFour.Six.adjust_prod
#print axioms DFour.Six.stable
#print axioms DFour.Six.stop
#print axioms DFour.Six.lengths
#print axioms DFour.Six.center
#print axioms DFour.Six.pair_positive
#print axioms DFour.Six.sum_good
#print axioms DFour.Six.sum_bad
#print axioms DFour.Six.finite_orders
#print axioms DFour.Six.reps
#print axioms DFour.Six.detector
#print axioms DFour.Six.signed
#print axioms DFour.Six.erased
#print axioms DFour.Six.collision
