import D4Deep

namespace DFour.Boundary
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l : ℕ} {x y z f g : k⟦X⟧}

variable {R : Type*} [CommRing R]

theorem transpose_short (x f g t : R) : Short x f g t ↔ Short x g f t := by
  suffices ∀ x f g t : R, Short x f g t → Short x g f t from
    ⟨this x f g t,this x g f t⟩
  intro x f g t
  rw [short_iff,short_iff]
  intro h v hv
  have i : x*v.1+ -f*v.2=0 := congrArg Prod.fst hv
  have j : -g*v.1+x*v.2=0 := congrArg Prod.snd hv
  obtain ⟨w,hw⟩ := h v.swap (by
    apply Prod.ext
    · change x*v.2 + -g*v.1 = 0
      rw [add_comm,j]
    · change -f*v.2+x*v.1=0
      rw [add_comm,i])
  refine ⟨w.swap,?_⟩
  have a : x*w.1+g*w.2=t*v.2 := congrArg Prod.fst hw
  have b : f*w.1+x*w.2=t*v.1 := congrArg Prod.snd hw
  apply Prod.ext
  · change x*w.2+f*w.1=t*v.1
    rw [add_comm,b]
  · change g*w.2+x*w.1=t*v.2
    rw [add_comm,a]

theorem shear {x g t : R} (hx : x ∣ g) :
    Short x 0 g t ↔ ∀ u, x*u=0 → x ∣ t*u := by
  obtain ⟨r,rfl⟩ := hx
  rw [short_iff]
  constructor
  · intro h u hu
    obtain ⟨w,hw⟩ := h (u,0) (by apply Prod.ext <;> simp [d,mat,hu])
    exact ⟨w.1+r*w.2,by
      have a : x*w.1+x*r*w.2=t*u := congrArg Prod.fst hw
      rw [←a];ring⟩
  intro h v hv
  have a : x*v.1+ -(x*r)*v.2=0 := congrArg Prod.fst hv
  have b : -0*v.1+x*v.2=0 := congrArg Prod.snd hv
  have p : x*v.2=0 := by simpa using b
  obtain ⟨u,hu⟩ := h v.1 (by linear_combination a+r*p)
  obtain ⟨w,hw⟩ := h v.2 p
  refine ⟨(u-r*w,w),?_⟩
  apply Prod.ext
  · change x*(u-r*w)+x*r*w=t*v.1
    rw [hu];ring
  · change 0*(u-r*w)+x*w=t*v.2
    rw [zero_mul,zero_add,hw]

/-- A capped order, treating invisible coordinates as order n. -/
def Ord (n : ℕ) (x : k⟦X⟧) (l : ℕ) :=
  ∃ u : k⟦X⟧, DJet.Val u l ∧ l≤n ∧ cut n x=cut n u

theorem visible (h : DJet.Val x l) (hl : l≤n) : Ord n x l := ⟨x,h,hl,rfl⟩

theorem hidden (h : X^n ∣ x) : Ord n x n := by
  refine ⟨X^n,DJet.Val.power _,le_rfl,?_⟩
  rw [(null_iff _).mpr h,(null_iff _).mpr (dvd_refl _)]

theorem exists_ord (n : ℕ) (x : k⟦X⟧) : ∃ l, Ord n x l := by
  by_cases h : X^n ∣ x
  · exact ⟨n,hidden h⟩
  obtain ⟨i,lt,v⟩ := DJet.truncated h
  exact ⟨i,visible v lt.le⟩

theorem Ord.le (h : Ord n x l) : l≤n := by obtain ⟨_,_,u,_⟩ := h;exact u

theorem Ord.dvd (h : Ord n x l) (hm : m≤n) : X^m ∣ x ↔ m≤l := by
  obtain ⟨u,v,_,e⟩ := h
  rw [←mod_div (DJet.Val.power m) hm,e,mod_div (DJet.Val.power m) hm,v.dvd]

theorem Ord.close (h : Ord n x l) (lt : l<n) {w : k⟦X⟧} (d : X^n ∣ w-x) :
    DJet.Val w l := by
  obtain ⟨u,v,_,e⟩ := h
  apply v.close lt
  rw [←null_iff,map_sub,←e,←map_sub,null_iff]
  exact d

/-- The largest nonzero width of the invisible endpoint. -/
theorem width (ox : Ord n x l) (og : Ord n g b) (zf : X^n ∣ f)
    (pos : 0<m) (hm : m≤min l b) :
    Width n m x f g ↔ n+m≤l+l := by
  obtain ⟨u,ou,un,cu⟩ := ox
  obtain ⟨v,ov,vn,cv⟩ := og
  have sqr : X^(n+m) ∣ u^2 ↔ n+m≤l+l := by rw [sq,(ou.mul ou).dvd]
  unfold Width
  rw [cu,cv,(null_iff _).mpr zf]
  by_cases bl : b≤l
  · have h := endpoint (x:=u) (g:=0) ov ((scale ov u).mpr (ou.dvd.mpr bl)) vn pos
      (show m≤b by omega)
    rw [Width,map_zero,mul_zero,sub_zero,sqr] at h
    rw [transpose_short];exact h
  · have h := endpoint (x:=u) (g:=0) ou (dvd_refl _) un pos (show m≤l by omega)
    rw [Width,map_zero,mul_zero,sub_zero,sqr,transpose_short,shear (dvd_refl _)] at h
    rw [shear (map_dvd _ ((scale ou v).mpr (ov.dvd.mpr (by omega))))]
    exact h

end
end DFour.Boundary

namespace DFour.Boundary
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l : ℕ} {x y z f g : k⟦X⟧}

theorem cap (ox : Ord n x l) (og : Ord n g b) (zf : X^n ∣ f) :
    Short (cut n x) (cut n f) (cut n g) (cut n (X^(min l b))) := by
  obtain ⟨u,ou,un,cu⟩ := ox
  obtain ⟨v,ov,vn,cv⟩ := og
  rw [cu,cv,(null_iff _).mpr zf]
  by_cases bl : b≤l
  · rw [min_eq_right bl,transpose_short,short_iff]
    obtain ⟨r,hr⟩ := map_dvd (cut n) ((scale ov (X^b)).mpr (dvd_refl _))
    intro w hw
    have i : -(cut n v)*w.1+cut n u*w.2=0 := congrArg Prod.snd hw
    refine ⟨(w.2*r,0),?_⟩
    apply Prod.ext
    · change cut n u*(w.2*r)+0*0=cut n (X^b)*w.1
      rw [hr];linear_combination r*i
    · change cut n v*(w.2*r)+cut n u*0=cut n (X^b)*w.2
      rw [hr];ring
  rw [min_eq_left (by omega : l≤b),shear (map_dvd _ ((scale ou v).mpr (ov.dvd.mpr (by omega))))]
  exact fun w _ => dvd_mul_of_dvd_left (map_dvd _ ((scale ou (X^l)).mpr (dvd_refl _))) w

/-- Test on the actual first homology quotient in every exponent. -/
def Reads (n : ℕ) (x f g : k⟦X⟧) (r : ℕ) :=
  ∀ m, Short (cut n x) (cut n f) (cut n g) (cut n (X^m)) ↔ r≤m

theorem exponent (ox : Ord n x l) (og : Ord n g b) (zf : X^n ∣ f) :
    Reads n x f g (min b (l+l-n)) := by
  intro m
  have ln := ox.le
  by_cases h : min l b ≤ m
  · refine iff_of_true ?_ (by omega)
    intro v
    obtain ⟨q,hq⟩ := map_dvd (cut n) (pow_dvd_pow (X:k⟦X⟧) h)
    rw [hq,mul_comm _ q,mul_smul,cap ox og zf v,smul_zero]
  have eq := width ox og zf (m:=m+1) (by omega) (by omega)
  rw [Width,Nat.add_sub_cancel] at eq
  exact ⟨fun s => by have := mt eq.mpr (not_not.mpr s);omega,
    fun s => by by_contra u; have := eq.mp u;omega⟩

theorem unique {r s : ℕ} (u : Reads n x f g r) (v : Reads n x f g s) : r=s :=
  le_antisymm ((u s).mp ((v s).mpr le_rfl)) ((v r).mp ((u r).mpr le_rfl))

theorem Ord.congr (h : Ord n x l) {w : k⟦X⟧} (d : cut n w=cut n x) :
    Ord n w l := by
  obtain ⟨u,v,le,e⟩ := h;exact ⟨u,v,le,d.trans e⟩

theorem Ord.mul (u : Ord n x a) (v : Ord n y b) :
    Ord n (x*y) (min n (a+b)) := by
  obtain ⟨s,os,_,hs⟩ := u
  obtain ⟨t,ot,_,ht⟩ := v
  apply Ord.congr (x:=s*t) _ (by rw [map_mul,hs,ht,map_mul])
  by_cases h : a+b≤n
  · rw [min_eq_right h];exact visible (os.mul ot) h
  · rw [min_eq_left (by omega : n≤a+b)]
    exact hidden ((os.mul ot).dvd.mpr (by omega))

/-- Orders of the other two factors are capped at n. This includes
the triple-zero case. -/
def Right (n : ℕ) (y z f g : k⟦X⟧) :=
  X^n ∣ f ∧ ((f=z ∧ g=y*half y z) ∨ (f=half y z ∧ g=y*z))

def Face (n : ℕ) (y z f g : k⟦X⟧) :=
  Right n y z f g ∨ Right n z y f g

variable [NeZero (2:k)]

theorem half_dvd : X^n ∣ half y z ↔ X^n ∣ y+z := by
  refine ⟨fun h => ?_,fun h => dvd_mul_of_dvd_right h _⟩
  have t := dvd_mul_of_dvd_right h (C k (2:k))
  rwa [half,←mul_assoc,inv2,one_mul] at t

theorem Right.profile (s : Right n y z f g) (oy : Ord n y a) :
    (X^n ∣ z ∨ X^n ∣ y+z) ∧ Ord n g (min n (a+a)) := by
  rcases s with ⟨d,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · refine ⟨Or.inl d,oy.mul ?_⟩
    have ci : DJet.Val (C k ((2:k)⁻¹)) 0 :=
      ⟨C k ((2:k)⁻¹),by rw [isUnit_iff_constantCoeff];simp [NeZero.ne (2:k)],by rw [pow_zero,one_mul]⟩
    have v : Ord n (y+f) a := oy.congr (by rw [map_add,(null_iff _).mpr d,add_zero])
    simpa only [zero_add,min_eq_right oy.le] using (visible ci (Nat.zero_le n)).mul v
  · have t := half_dvd.mp d
    refine ⟨Or.inr t,oy.mul ?_⟩
    obtain ⟨u,ou,h,eq⟩ := oy
    refine ⟨-u,ou.neg,h,?_⟩
    have w := (null_iff _).mpr t
    rw [map_add,eq] at w
    rw [map_neg,←add_eq_zero_iff_eq_neg',w]

end
end DFour.Boundary

namespace DFour.Boundary
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l : ℕ} {x y z f g : k⟦X⟧}

theorem Right.fixed (s : Right n y z f g) (og : Ord n g b)
    {yy zz : k⟦X⟧} (dy : X^n ∣ yy-y) (dz : X^n ∣ zz-z) :
    X^(n+b) ∣ yy*zz*half yy zz := by
  rw [←null_iff,map_sub,sub_eq_zero] at dy dz
  have h : cut n (half yy zz)=cut n (half y z) := by
    unfold half;rw [map_mul,map_add,dy,dz,map_mul,map_add]
  rw [pow_add]
  have bh : ∀ G, cut n G=cut n g → X^b ∣ G :=
    fun G e => ((og.congr e).dvd og.le).mpr le_rfl
  rcases s with ⟨d,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [mul_comm yy zz,mul_assoc]
    exact mul_dvd_mul (by rwa [←null_iff,dz,null_iff]) (bh _ (by rw [map_mul,dy,h,map_mul]))
  · rw [mul_comm (yy*zz)]
    exact mul_dvd_mul (by rwa [←null_iff,h,null_iff]) (bh _ (by rw [map_mul,dy,dz,map_mul]))

theorem Face.fixed (s : Face n y z f g) (og : Ord n g b)
    {yy zz : k⟦X⟧} (dy : X^n ∣ yy-y) (dz : X^n ∣ zz-z) :
    X^(n+b) ∣ yy*zz*half yy zz := by
  rcases s with s|s
  · exact s.fixed og dy dz
  rw [mul_comm yy zz,show half yy zz=half zz yy by unfold half;rw [add_comm]]
  exact s.fixed og dz dy

variable [NeZero (2:k)]

theorem solve (ox : Ord n x l) (oy : Ord n y a)
    (side : X^n ∣ z ∨ X^n ∣ y+z) (ok : n+min n (a+a) ≤ l+l) :
    Lifts n x y z := by
  have ln := ox.le
  have an := oy.le
  by_cases h : l=n
  · have d : X^n ∣ 0-x := by rw [zero_sub,dvd_neg];exact (ox.dvd le_rfl).mpr h.ge
    rcases side with s|s
    · exact ⟨0,y,0,d,by simp,by simpa using s,by simp [F]⟩
    exact ⟨0,y,-y,d,by simp,by rw [show -y-z= -(y+z) by ring,dvd_neg];exact s,
      by simp [F,half]⟩
  have av : DJet.Val y a := oy.close (by omega) (by simp)
  have xv : DJet.Val x l := ox.close (by omega) (by simp)
  have c : X^(n+(a+a)) ∣ F x y (-y) := by
    simp only [F,half,add_neg_cancel,mul_zero,sub_zero,sq]
    exact (xv.mul xv).dvd.mpr (by omega)
  obtain ⟨u,du,e⟩ := Deep.correctZ av av.neg (by omega : a<n)
    (by simp) ((scale av x).mpr (xv.dvd.mpr (by omega))) c
  rcases side with s|s
  · refine ⟨x,y,-y-u,by simp,by simp,?_,?_⟩
    · rw [show -y-u-z= -(u- -y)-z by ring];exact dvd_sub (dvd_neg.mpr du) s
    · rw [←e];unfold F half;ring
  refine ⟨x,y,u,by simp,by simp,?_,e⟩
  rw [show u-z=(u- -y)-(y+z) by ring];exact dvd_sub du s

theorem Face.solve (s : Face n y z f g) (ox : Ord n x l) (og : Ord n g b)
    (ok : n+b≤l+l) : Lifts n x y z := by
  have helper {y z : k⟦X⟧} (s : Right n y z f g) : Lifts n x y z := by
    obtain ⟨a,oa⟩ := exists_ord n y
    obtain ⟨side,v⟩ := s.profile oa
    have h : min n (a+a)≤b := (og.dvd v.le).mp ((v.dvd v.le).mpr le_rfl)
    exact Boundary.solve ox oa side (by omega)
  rcases s with s|s
  · exact helper s
  obtain ⟨xx,zz,yy,dx,dz,dy,e⟩ := helper s
  exact ⟨xx,yy,zz,dx,dy,dz,by rw [←e];unfold F half;ring⟩

end
end DFour.Boundary

namespace DFour.Boundary
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l : ℕ} {x y z f g : k⟦X⟧}

/-- Common T-adic content of three entries in the length-n ring.
For the periodic matrix use (x,f,g), for the jet use (x,y,z). -/
def Content (n : ℕ) (x f g : k⟦X⟧) (c : ℕ) :=
  c≤n ∧ ∀ i≤n, (cut n (X^i) ∣ cut n x ∧ cut n (X^i) ∣ cut n f ∧
    cut n (X^i) ∣ cut n g) ↔ i≤c

theorem matrix_content (ox : Ord n x l) (og : Ord n g b) (zf : X^n ∣ f) :
    Content n x f g (min l b) := by
  refine ⟨le_trans (min_le_left _ _) ox.le,?_⟩
  intro i hi
  rw [(null_iff _).mpr zf,mod_div (DJet.Val.power i) hi,mod_div (DJet.Val.power i) hi,
    ox.dvd hi,og.dvd hi,and_iff_right (dvd_zero _),le_min_iff]

theorem Content.unique {c d : ℕ} (u : Content n x f g c) (v : Content n x f g d) :
    c=d := le_antisymm ((v.2 c u.1).mp ((u.2 c u.1).mpr le_rfl))
      ((u.2 d v.1).mp ((v.2 d v.1).mpr le_rfl))

theorem Face.vanish (s : Face n y z f g) : X^n ∣ f := s.elim And.left And.left

variable [NeZero (2:k)]

theorem orders (s : Face n y z f g) (ox : Ord n x l) (og : Ord n g b) :
    (Lifts n x y z ↔ n+b≤l+l) ∧
    (∀ j, Reaches n j x y z ↔ j≤l+l ∨ n+b≤l+l) := by
  have ln := ox.le
  have bn := og.le
  have arc (t : Lifts n x y z) (j : ℕ) : Reaches n j x y z := by
    obtain ⟨u,v,w,du,dv,dw,e⟩ := t
    exact ⟨u,v,w,du,dv,dw,by rw [e];apply dvd_zero⟩
  have eq (j : ℕ) : Reaches n j x y z ↔ j≤l+l ∨ n+b≤l+l := by
    constructor
    · rintro ⟨u,v,w,du,dv,dw,t⟩
      by_cases ok : n+b≤l+l
      · exact Or.inr ok
      have ix := ox.close (by omega) du
      have prod := s.fixed og dv dw
      have e : X^(min j (n+b)) ∣ u^2 := by
        have d1 := dvd_trans (pow_dvd_pow _ (min_le_left j (n+b))) t
        have d2 := dvd_trans (pow_dvd_pow _ (min_le_right j (n+b))) prod
        simpa [F] using dvd_add d1 d2
      rw [sq,(ix.mul ix).dvd] at e
      omega
    intro h
    by_cases ok : n+b≤l+l
    · exact arc (s.solve ox og ok) _
    have dj : j≤l+l := by omega
    refine ⟨x,y,z,by simp,by simp,by simp,?_⟩
    have ix : DJet.Val x l := ox.close (by omega) (by simp)
    rw [F,sq]
    exact dvd_sub ((ix.mul ix).dvd.mpr dj) (dvd_trans (pow_dvd_pow _ (by omega : j≤n+b))
      (s.fixed og (by simp) (by simp)))
  exact ⟨⟨fun t => ((eq (n+b)).mp (arc t _)).elim id id,s.solve ox og⟩,eq⟩

/-- Only a single endpoint and its matrix content. No arrow is needed. -/
theorem detector {r c : ℕ} (s : Face n y z f g) (jet : X^n ∣ F x y z)
    (h : Reads n x f g r) (co : Content n x f g c) :
    (Lifts n x y z ↔ r=c) ∧ (∀ j, Reaches n j x y z ↔ j≤n+r ∨ r=c) := by
  obtain ⟨l,ox⟩ := exists_ord n x
  obtain ⟨b,og⟩ := exists_ord n g
  obtain ⟨d,v⟩ := orders s ox og
  have val := (v n).mp ⟨x,y,z,by simp,by simp,by simp,jet⟩
  have e := unique h (exponent ox og s.vanish)
  have i := co.unique (matrix_content ox og s.vanish)
  have ln := ox.le
  have bn := og.le
  constructor
  · rw [d];omega
  intro j
  rw [v];omega

end
end DFour.Boundary

namespace DFour.Boundary
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l : ℕ} {x y z f g : k⟦X⟧}

variable {u v : k⟦X⟧} {r s c : ℕ}

/-- Pick the invisible factor f. The other two factors are u,v.
They may themselves vanish in the triple-zero case. -/
def Label (n : ℕ) (y z f u v : k⟦X⟧) :=
  X^n ∣ f ∧ ((f=z ∧ u=y ∧ v=half y z) ∨
    (f=y ∧ u=z ∧ v=half y z) ∨ (f=half y z ∧ u=y ∧ v=z))

theorem Label.face (p : Label n y z f u v) : Face n y z f (u*v) := by
  rcases p with ⟨d,h⟩
  rcases h with ⟨hf,hu,hv⟩|⟨hf,hu,hv⟩|⟨hf,hu,hv⟩
  · exact Or.inl ⟨d,Or.inl ⟨hf,by rw [hu,hv]⟩⟩
  · exact Or.inr ⟨d,Or.inl ⟨hf,by rw [hu,hv];unfold half;rw [add_comm]⟩⟩
  · exact Or.inl ⟨d,Or.inr ⟨hf,by rw [hu,hv]⟩⟩

theorem transposed (ox : Ord n x l) (ou : Ord n u a) (d : X^n ∣ f) (v : k⟦X⟧) :
    Reads n x u (f*v) (min a (l+l-n)) := by
  intro m
  rw [transpose_short]
  exact exponent ox ou (dvd_mul_of_dvd_left d v) m

variable [NeZero (2:k)]

theorem half_order (d : X^n ∣ z) (oy : Ord n y a) : Ord n (half y z) a := by
  have ci : DJet.Val (C k ((2:k)⁻¹)) 0 :=
    ⟨C k ((2:k)⁻¹),by rw [isUnit_iff_constantCoeff];simp [NeZero.ne (2:k)],by rw [pow_zero,one_mul]⟩
  have t : Ord n (y+z) a := oy.congr (by rw [map_add,(null_iff _).mpr d,add_zero])
  simpa only [zero_add,min_eq_right oy.le] using (visible ci (Nat.zero_le n)).mul t

theorem Label.other (p : Label n y z f u v) (ou : Ord n u a) : Ord n v a := by
  rcases p with ⟨d,h⟩
  rcases h with ⟨hf,hu,hv⟩|⟨hf,hu,hv⟩|⟨hf,hu,hv⟩ <;> rw [hf] at d <;> rw [hu] at ou <;> rw [hv]
  · exact half_order d ou
  · rw [show half y z=half z y by unfold half;rw [add_comm]];exact half_order d ou
  · obtain ⟨w,ow,h,eq⟩ := ou
    refine ⟨-w,ow.neg,h,?_⟩
    have t := (null_iff _).mpr (half_dvd.mp d)
    rw [map_add,eq] at t
    rw [map_neg,←add_eq_zero_iff_eq_neg',t]

theorem Label.content (p : Label n y z f u v) (ox : Ord n x l) (ou : Ord n u a) :
    Content n x y z (min l a) := by
  have ov := p.other ou
  refine ⟨le_trans (min_le_left _ _) ox.le,?_⟩
  intro i hi
  rw [mod_div (DJet.Val.power i) hi,mod_div (DJet.Val.power i) hi,mod_div (DJet.Val.power i) hi,
    ox.dvd hi]
  have d := dvd_trans (pow_dvd_pow _ hi) p.1
  rcases p.2 with ⟨hf,hu,hv⟩|⟨hf,hu,hv⟩|⟨hf,hu,hv⟩ <;> rw [hu] at ou <;> rw [hf] at d
  · rw [ou.dvd hi,and_iff_left d,le_min_iff]
  · rw [ou.dvd hi,and_iff_right d,le_min_iff]
  · rw [hv] at ov
    rw [ou.dvd hi,ov.dvd hi,and_self,le_min_iff]

theorem profile (p : Label n y z f u v) (ox : Ord n x l) (ou : Ord n u a) :
    Reads n x f (u*v) (min (min n (a+a)) (l+l-n)) ∧
    Reads n x u (f*v) (min a (l+l-n)) ∧
    Reads n x v (f*u) (min a (l+l-n)) ∧
    (Lifts n x y z ↔ n+min n (a+a)≤l+l) ∧
    (∀ j, Reaches n j x y z ↔ j≤l+l ∨ n+min n (a+a)≤l+l) :=
  ⟨exponent ox (ou.mul (p.other ou)) p.1,transposed ox ou p.1 v,
    transposed ox (p.other ou) p.1 u,orders p.face ox (ou.mul (p.other ou))⟩

theorem jet_detector (p : Label n y z f u v) (jet : X^n ∣ F x y z)
    (h : Reads n x f (u*v) r) (co : Content n x y z c) :
    (Lifts n x y z ↔ r=min n (c+c)) ∧
    (∀ j, Reaches n j x y z ↔ j≤n+r ∨ r=min n (c+c)) := by
  obtain ⟨l,ox⟩ := exists_ord n x
  obtain ⟨a,ou⟩ := exists_ord n u
  obtain ⟨i,_,_,d,w⟩ := profile p ox ou
  have t := (w n).mp ⟨x,y,z,by simp,by simp,by simp,jet⟩
  have e := unique h i
  have b := co.unique (p.content ox ou)
  have ln := ox.le
  have an := ou.le
  constructor
  · rw [d];omega
  intro j
  rw [w];omega

/-- Two endpoints suffice without content unless both vanish. -/
theorem two_reads (p : Label n y z f u v) (jet : X^n ∣ F x y z)
    (h : Reads n x f (u*v) r) (h' : Reads n x u (f*v) s) (nz : r≠0) :
    (Lifts n x y z ↔ r=min n (s+s)) ∧
    (∀ j, Reaches n j x y z ↔ j≤n+r ∨ r=min n (s+s)) := by
  obtain ⟨l,ox⟩ := exists_ord n x
  obtain ⟨a,ou⟩ := exists_ord n u
  obtain ⟨i,k',_,d,w⟩ := profile p ox ou
  have t := (w n).mp ⟨x,y,z,by simp,by simp,by simp,jet⟩
  have e := unique h i
  have b := unique h' k'
  have ln := ox.le
  have an := ou.le
  constructor
  · rw [d];omega
  intro j
  rw [w];omega

end
end DFour.Boundary

namespace DFour.Boundary
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l : ℕ} {x y z f g : k⟦X⟧}

abbrev Node (n : ℕ) (x f g : k⟦X⟧) := H (cut n x) (cut n f) (cut n g)

theorem dead (h : Reads n x f g 0) : Subsingleton (Node n x f g) := by
  have s := (h 0).mpr le_rfl
  simp only [Short,pow_zero,map_one,one_smul] at s
  exact ⟨fun u v => (s u).trans (s v).symm⟩

/-- Once the vertices are zero, these equivalences intertwine every
linear arrow, simultaneously for any choices of oriented edges. -/
def trivialIso {R M P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup P]
    [Module R M] [Module R P] [Subsingleton M] [Subsingleton P] : M ≃ₗ[R] P where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _
  map_smul' _ _ := Subsingleton.elim _ _

theorem intertwine {R M P M' P' : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup M'] [AddCommGroup P']
    [Module R M] [Module R P] [Module R M'] [Module R P']
    [Subsingleton M] [Subsingleton P] [Subsingleton M'] [Subsingleton P']
    (A : M →ₗ[R] P) (B : M' →ₗ[R] P') (u : M) :
    trivialIso (R:=R) (M:=P) (P:=P') (A u) = B (trivialIso (R:=R) (M:=M) (P:=M') u) := Subsingleton.elim _ _

def Erased (n : ℕ) (x y z : k⟦X⟧) :=
  Subsingleton (Node n x y (z*half y z)) ∧ Subsingleton (Node n x z (y*half y z)) ∧
  Subsingleton (Node n x (half y z) (y*z))

variable [NeZero (2:k)]

theorem triple_zero (hy : X^n ∣ y) (hz : X^n ∣ z) (ox : Ord n x l) :
    Reads n x z (y*half y z) (l+l-n) ∧
    Reads n x y (z*half y z) (l+l-n) ∧
    Reads n x (half y z) (y*z) (l+l-n) ∧
    (Lifts n x y z ↔ X^n ∣ x) ∧
    (∀ j, Reaches n j x y z ↔ j≤l+l ∨ X^n ∣ x) := by
  have p : Label n y z z y (half y z) := ⟨hz,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have t := profile p ox (hidden hy)
  have ln := ox.le
  rw [min_eq_left (show n≤n+n by omega),min_eq_right (show l+l-n≤n by omega),
    mul_comm z y] at t
  rw [ox.dvd le_rfl,show n≤l ↔ n+n≤l+l by omega]
  exact t

theorem invisible_x {u v : k⟦X⟧} (p : Label n y z f u v) (hx : X^n ∣ x) :
    Lifts n x y z := by
  obtain ⟨a,ou⟩ := exists_ord n u
  exact (profile p (hidden hx) ou).2.2.2.1.mpr (by omega)

/-- The only ambiguous case without content. On a centered jet with
zero maximum exponent the exact obstruction occurs at length n. -/
theorem zero_gate {u v : k⟦X⟧} {c : ℕ} (hn : 0<n)
    (p : Label n y z f u v) (jet : X^n ∣ F x y z)
    (h : Reads n x f (u*v) 0) (co : Content n x y z c) :
    (Lifts n x y z ↔ c=0) ∧
    (∀ j, Reaches n j x y z ↔ j≤n ∨ c=0) ∧
    (0<c → ∃ q, n=q+q) := by
  obtain ⟨d,w⟩ := jet_detector p jet h co
  refine ⟨by rw [d];omega,fun j => by rw [w];omega,?_⟩
  intro hc
  obtain ⟨l,ox⟩ := exists_ord n x
  obtain ⟨a,ou⟩ := exists_ord n u
  obtain ⟨i,_,_,_,t⟩ := profile p ox ou
  have j := (t n).mp ⟨x,y,z,by simp,by simp,by simp,jet⟩
  have e := unique h i
  have b := co.unique (p.content ox ou)
  exact ⟨l,by omega⟩

theorem length_one {u v : k⟦X⟧} (p : Label 1 y z f u v) (jet : X^1 ∣ F x y z) :
    Lifts 1 x y z := by
  obtain ⟨l,ox⟩ := exists_ord 1 x
  obtain ⟨a,ou⟩ := exists_ord 1 u
  have t := (profile p ox ou).2.2.2.2 1
  have val := t.mp ⟨x,y,z,by simp,by simp,by simp,jet⟩
  exact invisible_x p ((ox.dvd le_rfl).mpr (by omega))

theorem erased_pair (k : Type*) [Field k] [NeZero (2:k)] :
    let t : k⟦X⟧ := X
    t^2 ∣ F t 1 0 ∧ t^2 ∣ F t t 0 ∧
    Erased 2 t 1 0 ∧ Erased 2 t t 0 ∧
    Content 2 t 1 0 0 ∧ Content 2 t t 0 1 ∧
    Lifts 2 t 1 0 ∧ ¬ Lifts 2 t t 0 ∧ (∀ j, Reaches 2 j t t 0 ↔ j≤2) := by
  intro t
  have ox : Ord 2 t 1 := visible (by simpa [t] using (DJet.Val.power (k:=k) 1)) (by decide)
  have ou : Ord 2 (1:k⟦X⟧) 0 := visible (by simpa using (DJet.Val.power (k:=k) 0)) (by decide)
  have p (u : k⟦X⟧) : Label 2 u 0 0 u (half u 0) := ⟨dvd_zero _,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have blank (u : k⟦X⟧) (a : ℕ) (ov : Ord 2 u a) : Erased 2 t u 0 := by
    obtain ⟨i,s,r,_⟩ := profile (p u) ox ov
    unfold Erased
    rw [mul_comm u 0]
    exact ⟨dead (by simpa using s),dead (by simpa using i),dead (by simpa using r)⟩
  obtain ⟨_,_,_,d,w⟩ := profile (p t) ox ox
  exact ⟨by simp [F],by simp [F],blank _ _ ou,blank _ _ ox,
    (p 1).content ox ou,(p t).content ox ox,
    (profile (p 1) ox ou).2.2.2.1.mpr (by decide),mt d.mp (by decide),
    fun j => (w j).trans (by omega)⟩

end
end DFour.Boundary

#print axioms DFour.Boundary.transpose_short
#print axioms DFour.Boundary.shear
#print axioms DFour.Boundary.visible
#print axioms DFour.Boundary.hidden
#print axioms DFour.Boundary.exists_ord
#print axioms DFour.Boundary.Ord.le
#print axioms DFour.Boundary.Ord.dvd
#print axioms DFour.Boundary.Ord.close
#print axioms DFour.Boundary.width
#print axioms DFour.Boundary.cap
#print axioms DFour.Boundary.exponent
#print axioms DFour.Boundary.unique
#print axioms DFour.Boundary.Ord.congr
#print axioms DFour.Boundary.Ord.mul
#print axioms DFour.Boundary.half_dvd
#print axioms DFour.Boundary.Right.profile
#print axioms DFour.Boundary.Right.fixed
#print axioms DFour.Boundary.Face.fixed
#print axioms DFour.Boundary.solve
#print axioms DFour.Boundary.Face.solve
#print axioms DFour.Boundary.matrix_content
#print axioms DFour.Boundary.Content.unique
#print axioms DFour.Boundary.Face.vanish
#print axioms DFour.Boundary.orders
#print axioms DFour.Boundary.detector
#print axioms DFour.Boundary.Label.face
#print axioms DFour.Boundary.transposed
#print axioms DFour.Boundary.half_order
#print axioms DFour.Boundary.Label.other
#print axioms DFour.Boundary.Label.content
#print axioms DFour.Boundary.profile
#print axioms DFour.Boundary.jet_detector
#print axioms DFour.Boundary.two_reads
#print axioms DFour.Boundary.dead
#print axioms DFour.Boundary.intertwine
#print axioms DFour.Boundary.triple_zero
#print axioms DFour.Boundary.invisible_x
#print axioms DFour.Boundary.zero_gate
#print axioms DFour.Boundary.length_one
#print axioms DFour.Boundary.erased_pair
