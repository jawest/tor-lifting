import D4Boundary

namespace DFour.AllVisible
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

def residual (x u v w : k⟦X⟧) := x^2-u*v*w

/-- A and B are the two equally shallow factors. -/
def ImageTest (n i : ℕ) (x u v w : k⟦X⟧) :=
  Invisible (cut n x) (cut n u) (cut n v) (cut n w) (cut n (X^i))

def Stats (n : ℕ) (x u v w : k⟦X⟧) (r i s : ℕ) :=
  Boundary.Reads n x u (v*w) r ∧
  (∀ j, ImageTest n j x u v w ↔ i≤j) ∧ Boundary.Reads n x w (u*v) s

theorem level (ox : DJet.Val x l) (oy : DJet.Val y a) (oz : DJet.Val z b)
    (hn : l≤n) (hm : max a b ≤ m) (ml : m≤l) (bound : m≤a+b)
    (start : X^(n+max a b) ∣ residual x y z w) :
    ImageTest n (a+b-m) x y z w ↔ X^(n+m) ∣ residual x y z w := by
  let r := a+b-m
  have hr : r+m=a+b := by omega
  obtain ⟨A,hA⟩ := (scale oy x).mpr (ox.dvd.mpr (by omega))
  obtain ⟨B,hB⟩ := (scale oz x).mpr (ox.dvd.mpr (by omega))
  let Δ := w-A*B
  have hf : residual x y z w= -(y*z*Δ) := by
    unfold residual Δ
    rw [sq,show x*x=y*A*(z*B) from congrArg₂ (·*·) hA hB]
    ring
  rw [hf,dvd_neg] at start ⊢
  have u : X^n ∣ z*Δ := (cancel oy _ _).mp (by
    rw [←mul_assoc]
    exact dvd_trans (pow_dvd_pow _ (by omega)) start)
  have v : X^n ∣ y*Δ := (cancel oz _ _).mp (by
    rw [←mul_assoc,mul_comm z y]
    exact dvd_trans (pow_dvd_pow _ (by omega)) start)
  have t : X^(a+b) ∣ X^r*x := by
    rw [←hr,pow_add]
    exact mul_dvd_mul (dvd_refl _) (ox.dvd.mpr ml)
  have ty : y ∣ X^r*B := by
    rw [scale oy,←cancel oz,add_comm b,mul_left_comm,←hB]
    exact t
  have tz : z ∣ X^r*A := by
    rw [scale oz,←cancel oy,mul_left_comm,←hA]
    exact t
  have eq := matrix_test (y:=cut n y) (z:=cut n z) (t:=cut n (X^r)) (x:=cut n x) (h:=cut n (w)) (A:=cut n A) (B:=cut n B)
    (by rw [←map_mul,hA]) (by rw [←map_mul,hB])
    (by rw [←map_mul,←map_sub,←map_mul,null_iff]; exact u)
    (by rw [←map_mul,←map_sub,←map_mul,null_iff]; exact v)
    (by rw [←map_mul];exact map_dvd _ ty) (by rw [←map_mul];exact map_dvd _ tz)
    (through oy oz (by omega) (r:=r) (by omega))
  change ImageTest n r x y z w ↔ _
  rw [ImageTest,eq,←map_mul,←map_sub,←map_mul,null_iff]
  have c := cancel (oy.mul oz) Δ (n-r)
  have d := cancel (DJet.Val.power (k:=k) r) Δ (n-r)
  rw [show a+b+(n-r)=n+m by omega] at c
  rw [show r+(n-r)=n by omega] at d
  exact d.trans c.symm

theorem cap (oy : DJet.Val u a) (n : ℕ) (x v : k⟦X⟧) :
    Short (cut n x) (cut n u) (cut n v) (cut n (X^a)) := by
  obtain ⟨q,hq⟩ := map_dvd (cut n) ((scale oy (X^a)).mpr (dvd_refl _))
  rw [short_iff]
  intro t ht
  have p : -(cut n u)*t.1+cut n x*t.2=0 := congrArg Prod.snd ht
  refine ⟨(t.2*q,0),?_⟩
  apply Prod.ext
  · change cut n x*(t.2*q)+cut n v*0=cut n (X^a)*t.1
    rw [hq];linear_combination q*p
  · change cut n u*(t.2*q)+cut n x*0=cut n (X^a)*t.2
    rw [hq];ring

theorem measured (ou : DJet.Val u a) (ow : DJet.Val w b) (n : ℕ) (x v : k⟦X⟧) :
    ∃ r i s, Stats n x u v w r i s := by
  have get {u : k⟦X⟧} {a : ℕ} (ou : DJet.Val u a) (v : k⟦X⟧) :
      ∃ r, Boundary.Reads n x u v r :=
    Deep.first (fun m => Short (cut n x) (cut n u) (cut n v) (cut n (X^m))) (cap ou n x v)
      (by
        intro i j hij h t
        obtain ⟨q,hq⟩ := map_dvd (cut n) (pow_dvd_pow (X:k⟦X⟧) hij)
        rw [hq,mul_comm _ q,mul_smul,h t,smul_zero])
  obtain ⟨r,hr⟩ := get ou (v*w)
  obtain ⟨s,hs⟩ := get ow (u*v)
  have kill : ImageTest n r x u v w := by
    have t := (hr r).mpr le_rfl
    rw [map_mul] at t
    intro z;rw [←map_smul,t z,map_zero]
  obtain ⟨i,hi⟩ := Deep.first (fun j => ImageTest n j x u v w) kill (by
    intro i j hij h t
    obtain ⟨q,hq⟩ := map_dvd (cut n) (pow_dvd_pow (X:k⟦X⟧) hij)
    rw [hq,mul_comm _ q,mul_smul,h t,smul_zero])
  exact ⟨r,i,s,hr,hi,hs⟩

theorem limits (ou : DJet.Val u a) (ov : DJet.Val v a) (ow : DJet.Val w b)
    (h : Stats n x u v w r i s) : i≤r ∧ r≤a ∧ s≤b ∧ s≤a+a := by
  have t := (h.1 r).mpr le_rfl
  rw [map_mul] at t
  refine ⟨(h.2.1 r).mp ?_,(h.1 _).mp (cap ou n x _),
    (h.2.2 _).mp (cap ow n x _),(h.2.2 _).mp ?_⟩
  · intro z;rw [←map_smul,t z,map_zero]
  · rw [Boundary.transpose_short];exact cap (ou.mul ov) n x w

end
end DFour.AllVisible

namespace DFour.AllVisible
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

/-- When x is a lowest-order entry, one coordinate cycle controls both
the source exponent and the image exponent. -/
theorem bottom (ox : DJet.Val x l) (ou : DJet.Val u a) (ov : DJet.Val v b)
    (la : l≤a) (lb : l≤b) (ln : l≤n)
    (kill : ImageTest n i x u v w) : l+l≤n+i := by
  let t := cut (k:=k) n (X^(n-l))
  have ann : cut n x*t=0 := by
    unfold t
    rw [←map_mul,null_iff,(ox.mul (DJet.Val.power _)).dvd]; omega
  obtain ⟨c,hc⟩ := map_dvd (cut n) ((scale ox u).mpr (ou.dvd.mpr la))
  obtain ⟨q,hq⟩ := map_dvd (cut n) ((scale ox v).mpr (ov.dvd.mpr lb))
  rw [ImageTest,Invisible,killed] at kill
  have cyc : d (cut n x) (cut n u) (cut n v*cut n w) (t,0)=0 := by
    apply Prod.ext
    · change cut n x*t + _*0=0;rw [ann,mul_zero,add_zero]
    · change -cut n u*t + cut n x*0=0
      rw [hc];linear_combination -c*ann
  obtain ⟨p,hp⟩ := kill _ cyc
  have e : cut n v*p.1+cut n x*p.2=cut n (X^i)*(1*t+0*0) := congrArg Prod.snd hp
  have dvd : cut n x ∣ cut n (X^i)*t := ⟨q*p.1+p.2,by rw [hq] at e;linear_combination -e⟩
  unfold t at dvd
  rw [←map_mul,mod_div ox ln,←pow_add,(DJet.Val.power _).dvd] at dvd
  omega

theorem wide (ox : DJet.Val x l) (ou : DJet.Val u a) (ov : DJet.Val v b)
    (ln : l≤n) (ma : m≤a) (mb : m≤b) (p : 0<m)
    (dF : X^(n+m) ∣ x^2-u*v) : Width n m x u v := by
  by_cases h : a≤l
  · exact (endpoint ou ((scale ou x).mpr (ox.dvd.mpr h)) (by omega) p ma).mpr dF
  by_cases t : b≤l
  · rw [Width,Boundary.transpose_short]
    rw [mul_comm u v] at dF
    exact (endpoint ov ((scale ov x).mpr (ox.dvd.mpr t)) (by omega) p mb).mpr dF
  have d2 : X^(l+l+1) ∣ u*v := (ou.mul ov).dvd.mpr (by omega)
  have nx : n+m≤l+l := by
    by_contra bad
    have q : X^(l+l+1) ∣ x^2 := by
      simpa using dvd_add (dvd_trans (pow_dvd_pow _ (show l+l+1≤n+m by omega)) dF) d2
    rw [sq,(ox.mul ox).dvd] at q;omega
  let r := cut (k:=k) n (X^(n-l))
  have e : cut n x*r=0 := by
    unfold r;rw [←map_mul,null_iff,(ox.mul (DJet.Val.power _)).dvd];omega
  have f : cut n u*r=0 := by
    unfold r;rw [←map_mul,null_iff,(ou.mul (DJet.Val.power _)).dvd];omega
  rw [Width,short_iff]
  intro kill
  obtain ⟨q,hq⟩ := kill (r,0) (by
    apply Prod.ext
    · change cut n x*r + _*0=0;rw [e,mul_zero,add_zero]
    · change -cut n u*r + cut n x*0=0;linear_combination -f)
  obtain ⟨s,hs⟩ := map_dvd (cut n) ((scale ox v).mpr (ov.dvd.mpr (by omega)))
  have eq : cut n x*q.1+cut n v*q.2=cut n (X^(m-1))*r := congrArg Prod.fst hq
  have d : cut n x ∣ cut n (X^(m-1))*r := ⟨q.1+s*q.2,by rw [←eq,hs];ring⟩
  unfold r at d
  rw [←map_mul,mod_div ox ln,←pow_add,(DJet.Val.power _).dvd] at d
  omega

end
end DFour.AllVisible

namespace DFour.AllVisible
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

/-- The class with second coordinate T^(a-r) gives two independent
necessary divisibilities for image annihilation. -/
theorem witness (ox : DJet.Val x l) (ou : DJet.Val u a) (ov : DJet.Val v a)
    (ln : l≤n) (al : a≤l) (ra : r≤a)
    (dF : X^(n+r) ∣ residual x u v w) (kill : ImageTest n i x u v w) :
    a+r ≤ i+l ∧ (i<r → X^(n+(a+r-i)) ∣ residual x u v w) := by
  obtain ⟨A,hA⟩ := (scale ou x).mpr (ox.dvd.mpr al)
  obtain ⟨B,hB⟩ := (scale ov x).mpr (ox.dvd.mpr al)
  let Δ := w-A*B
  have hf : residual x u v w= -(u*v*Δ) := by
    unfold residual Δ
    rw [sq,show x*x=u*A*(v*B) from congrArg₂ (·*·) hA hB]
    ring
  rw [hf,dvd_neg] at dF ⊢
  let t : k⟦X⟧ := X^(a-r)
  have ht : DJet.Val t (a-r) := DJet.Val.power _
  have top : X^n ∣ v*Δ*t := by
    rw [←cancel ou,←mul_assoc,←mul_assoc,
      show a+n=n+r+(a-r) by omega,pow_add]
    exact mul_dvd_mul dF (dvd_refl _)
  have ca : cut n x=cut n u*cut n A := by rw [←map_mul,hA]
  have cb : cut n x=cut n v*cut n B := by rw [←map_mul,hB]
  have h0 : cut n v*(cut n w-cut n A*cut n B)*cut n t=0 := by
    rw [←map_mul,←map_sub,←map_mul,←map_mul,null_iff];exact top
  have cyc : d (cut n x) (cut n u) (cut n v*cut n w) (cut n A*cut n t,cut n t)=0 := by
    apply Prod.ext
    · change cut n x*(cut n A*cut n t)+ -(cut n v*cut n w)*cut n t=0
      rw [cb];linear_combination -h0
    · change -cut n u*(cut n A*cut n t)+cut n x*cut n t=0
      rw [ca];ring
  rw [ImageTest,Invisible,killed] at kill
  obtain ⟨p,hp⟩ := kill _ cyc
  have e : cut n x*p.1+cut n u*cut n w*p.2=
      cut n (X^i)*(0*(cut n A*cut n t)+cut n w*cut n t) := congrArg Prod.fst hp
  have j : cut n v*p.1+cut n x*p.2=
      cut n (X^i)*(1*(cut n A*cut n t)+0*cut n t) := congrArg Prod.snd hp
  constructor
  · have q : cut n v ∣ cut n (X^i)*(cut n A*cut n t) :=
      ⟨p.1+cut n B*p.2,by rw [cb] at j;linear_combination -j⟩
    rw [←map_mul,←map_mul,mod_div ov (by omega),←cancel ou,
      show u*(X^i*(A*t))=X^i*(x*t) by rw [hA];ring,
      ((DJet.Val.power _).mul (ox.mul ht)).dvd] at q
    omega
  intro ir
  have w2 : cut n Δ*(cut n (X^i)*cut n t-cut n u*p.2)=0 := by
    unfold Δ;rw [map_sub,map_mul]
    linear_combination -e+cut n B*j+p.1*cb-cut n B*p.2*ca
  obtain ⟨q,hq⟩ := (show Function.Surjective (cut (k:=k) n) from Ideal.Quotient.mk_surjective) p.2
  rw [←hq,←map_mul,←map_mul,←map_sub,←map_mul,null_iff,mul_comm] at w2
  have op : DJet.Val (X^i*t-u*q) (i+(a-r)) := by
    apply ((DJet.Val.power i).mul ht).close (by omega : i+(a-r)<a)
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact dvd_mul_of_dvd_left (ou.dvd.mpr le_rfl) _
  have c := (cancel op Δ (n-(i+(a-r)))).mp (by rwa [Nat.add_sub_of_le (by omega)])
  rw [show n+(a+r-i)=a+a+(n-(i+(a-r))) by omega,cancel (ou.mul ov)]
  exact c

end
end DFour.AllVisible

namespace DFour.AllVisible
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

def Gap (n a l j : ℕ) (g : k⟦X⟧) :=
  j≤l ∧ j≤a+a ∧ X^(n+j) ∣ g ∧
    (j<l → j<a+a → ¬ X^(n+(j+1)) ∣ g)

theorem exists_gap (a l : ℕ) (jet : X^n ∣ x) : ∃ j, Gap n a l j x := by
  by_cases p : X^(n+min l (a+a)) ∣ x
  · exact ⟨min l (a+a),by omega,by omega,p,fun h k => by omega⟩
  obtain ⟨m,hm,om⟩ := DJet.truncated p
  have := om.dvd.mp jet
  exact ⟨m-n,by omega,by omega,om.dvd.mpr (by omega),fun _ _ => by rw [om.dvd];omega⟩

theorem mismatch {q : ℕ} (ox : DJet.Val x l) (op : DJet.Val y q)
    (ne : l+l≠q) : DJet.Val (x^2-y) (min (l+l) q) := by
  rw [sq]
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le]
    apply (ox.mul ox).close h
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg];exact op.dvd.mpr le_rfl
  rw [min_eq_right h.le]
  apply op.neg.close h
  rw [sub_neg_eq_add,sub_add_cancel]
  exact (ox.mul ox).dvd.mpr le_rfl

theorem match_forced (ox : DJet.Val x l) (ou : DJet.Val u a) (ov : DJet.Val v a)
    (ow : DJet.Val w b) (ln : l<n) (bn : b<n)
    (near : X^(n+min l (a+a)) ∣ residual x u v w) : l+l=a+a+b := by
  by_contra ne
  have := (mismatch ox ((ou.mul ov).mul ow) ne).dvd.mp near
  omega

theorem high_floor (ox : DJet.Val x l) (ou : DJet.Val u a) (ov : DJet.Val v a)
    (ow : DJet.Val w b) (ln : l≤n) (h : Stats n x u v w r i s)
    (d : Gap n a l j (residual x u v w)) : min b j≤s := by
  by_contra t
  obtain ⟨jl,ja,g,_⟩ := d
  have q := wide ox ow (ou.mul ov) ln (m:=s+1) (by omega) (by omega)
    (by omega) (by
      rw [mul_comm w]
      exact dvd_trans (pow_dvd_pow _ (show n+(s+1)≤n+j by omega)) g)
  rw [Width,Nat.add_sub_cancel,h.2.2] at q
  exact q le_rfl

end
end DFour.AllVisible

namespace DFour.AllVisible
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

theorem read_depth (ox : DJet.Val x l) (ou : DJet.Val u a) (ov : DJet.Val v a)
    (ow : DJet.Val w b) (ab : a≤b) (ln : l≤n) (bn : b≤n)
    (h : Stats n x u v w r i s) (d : Gap n a l j (residual x u v w)) :
    r=min a j ∧ j+i=r+r := by
  obtain ⟨jl,ja,g,last⟩ := d
  obtain ⟨ir,ra,_,_⟩ := limits ou ov ow h
  have kill := (h.2.1 i).mpr le_rfl
  by_cases la : l<a
  · have p := mismatch ox ((ou.mul ov).mul ow) (by omega : l+l≠a+a+b)
    rw [min_eq_left (by omega : l+l≤a+a+b)] at p
    have t := p.dvd.mp g
    have z0 : X^n ∣ v*w := (ov.mul ow).dvd.mpr (by omega)
    have eq := Boundary.exponent (Boundary.visible ox ln)
      (Boundary.visible ou (by omega : a≤n)) z0
    have bnd := (eq (min a (l+l-n))).mpr le_rfl
    rw [Boundary.transpose_short,h.1] at bnd
    have bot := bottom ox ou ov la.le la.le ln kill
    have endv := last (by omega) (by omega)
    unfold residual at endv
    rw [p.dvd] at endv
    omega
  have start (t : ℕ) (pos : 0<t) (hi : t≤a) :
      X^(n+t) ∣ residual x u v w ↔ t≤r := by
    have eq := endpoint (g:=v*w) ou ((scale ou x).mpr (ox.dvd.mpr (by omega)))
      (by omega : a≤n) pos hi
    rw [Width,←mul_assoc,h.1] at eq
    unfold residual;rw [←eq];omega
  have low : r=min a j := by
    by_cases t : r<min a j
    · have := (start (r+1) (by omega) (by omega)).mp
        (dvd_trans (pow_dvd_pow _ (by omega : n+(r+1)≤n+j)) g)
      omega
    by_contra bad
    exact last (by omega) (by omega) ((start (j+1) (by omega) (by omega)).mpr (by omega))
  refine ⟨low,?_⟩
  have q := witness ox ou ov ln (by omega) ra
    (dvd_trans (pow_dvd_pow _ (by omega : n+r≤n+j)) g) kill
  by_cases lt : j<a
  · by_cases k : i<r
    · exact (last (by omega) (by omega) (dvd_trans
        (pow_dvd_pow _ (by omega : n+(j+1)≤n+(a+r-i))) (q.2 k))).elim
    omega
  have st := dvd_trans (pow_dvd_pow _ (by omega : n+max a a≤n+j)) g
  have p := (level ox ou ov ln (by omega : max a a≤j) jl ja st).mpr g
  rw [h.2.1] at p
  have t := q.1
  by_cases b' : j+i<r+r
  · have z0 := (level ox ou ov ln (by omega : max a a≤j+1) (by omega)
      (by omega) st).mp ((h.2.1 _).mpr (by omega))
    exact (last (by omega) (by omega) z0).elim
  omega

def Good (a r i s : ℕ) := a=0 ∨ (0<r ∧ s+i+i=r+r)

theorem score (ox : DJet.Val x l) (ou : DJet.Val u a) (ov : DJet.Val v a)
    (ow : DJet.Val w b) (ab : a≤b) (ln : l<n) (bn : b<n)
    (h : Stats n x u v w r i s) (d : Gap n a l j (residual x u v w)) :
    Good a r i s ↔ j=min l (a+a) := by
  have hs := high_floor ox ou ov ow ln.le h d
  obtain ⟨rs,eq⟩ := read_depth ox ou ov ow ab ln.le bn.le h d
  obtain ⟨_,_,sb,sa⟩ := limits ou ov ow h
  obtain ⟨jl,ja,g,last⟩ := d
  unfold Good
  constructor
  · intro t
    by_contra bad
    have hi : j+j<a+a+b := by
      by_contra small
      have p := mismatch ox ((ou.mul ov).mul ow) (by omega : l+l≠a+a+b)
      have := p.dvd.mp g
      omega
    omega
  intro t
  rw [t] at g
  have q := match_forced ox ou ov ow ln bn g
  omega

end
end DFour.AllVisible

namespace DFour.AllVisible
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

structure Pair (n a b : ℕ) (y z u v w : k⟦X⟧) : Prop where
  low : DJet.Val u a
  tie : DJet.Val v a
  high : DJet.Val w b
  ab : a≤b
  bn : b<n
  labels : (u=y ∧ v=z ∧ w=half y z) ∨
    (u=y ∧ v=half y z ∧ w=z) ∨ (u=z ∧ v=half y z ∧ w=y)

theorem Pair.eq (p : Pair n a b y z u v w) (x : k⟦X⟧) :
    F x y z=residual x u v w := by
  unfold F residual
  rcases p.labels with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring

theorem Pair.bounds (p : Pair n a b y z u v w) : X^a ∣ y ∧ X^a ∣ z := by
  have d := p.low.dvd.mpr le_rfl
  have e := p.tie.dvd.mpr le_rfl
  have f := p.high.dvd.mpr p.ab
  rcases p.labels with ⟨h1,h2,_⟩|⟨h1,_,h2⟩|⟨h1,_,h2⟩ <;> rw [←h1,←h2]
  · exact ⟨d,e⟩
  · exact ⟨d,f⟩
  · exact ⟨f,d⟩

variable [NeZero (2:k)]

theorem half_low (oy : DJet.Val y a) (oz : DJet.Val z b) (lt : a<b) :
    DJet.Val (half y z) a := by
  have ci : DJet.Val (C k ((2:k)⁻¹)) 0 :=
    ⟨C k ((2:k)⁻¹),by rw [isUnit_iff_constantCoeff];simp [NeZero.ne (2:k)],by rw [pow_zero,one_mul]⟩
  have t : DJet.Val (y+z) a := oy.close lt (by simpa using oz.dvd.mpr le_rfl)
  simpa only [zero_add] using ci.mul t

theorem choose_pair {c : ℕ} (oy : DJet.Val y a) (oz : DJet.Val z b)
    (oh : DJet.Val (half y z) c) (an : a<n) (bn : b<n) (cn : c<n) :
    ∃ u v w, Pair n (min a b) (max a (max b c)) y z u v w := by
  rcases lt_trichotomy a b with h|h|h
  · have t := (half_low oy oz h).unique oh
    rw [show min a b=a by omega,show max a (max b c)=b by omega]
    exact ⟨y,half y z,z,oy,half_low oy oz h,oz,h.le,bn,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  · subst b
    have t : a≤c := oh.dvd.mp (dvd_mul_of_dvd_right (dvd_add
      (oy.dvd.mpr le_rfl) (oz.dvd.mpr le_rfl)) _)
    rw [min_self,show max a (max a c)=c by omega]
    exact ⟨y,z,half y z,oy,oz,oh,t,cn,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have q := half_low oz oy h
  rw [show half z y=half y z by unfold half;rw [add_comm]] at q
  have t := q.unique oh
  rw [show min a b=b by omega,show max a (max b c)=a by omega]
  exact ⟨z,half y z,y,oz,q,oy,h.le,an,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩

theorem reflect (oy : DJet.Val y a) (oz : DJet.Val z b) (h : a<b) (bn : b<n)
    (yx : y ∣ x) (t : X^(n+(a+a)) ∣ F x y z) : ∃ zz, X^n ∣ zz-z ∧ F x y zz=0 := by
  have nz : DJet.Val (-y-z) a := oy.neg.close h (by
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg];exact oz.dvd.mpr le_rfl)
  have s : X^(a+1) ∣ y+(-y-z) := by
    rw [show y+(-y-z)= -z by ring,dvd_neg];exact oz.dvd.mpr h
  have same (v : k⟦X⟧) : F x y (-y-v)=F x y v := by unfold F half;ring
  obtain ⟨v,dv,e⟩ := Deep.correctZ oy nz (by omega : a<n) s yx (by rwa [same])
  refine ⟨-y-v,?_,by rw [same,e]⟩
  rw [show -y-v-z= -(v-(-y-z)) by ring,dvd_neg]
  exact dv

end
end DFour.AllVisible

namespace DFour.AllVisible
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

variable [NeZero (2:k)]

/-- In the equal-leading-order branch large l forces the third
linear factor to be strictly deeper, even in characteristic three. -/
theorem repair (p : Pair n a b y z u v w) (ox : DJet.Val x l) (ln : l<n)
    (near : X^(n+min l (a+a)) ∣ F x y z) : Lifts n x y z := by
  by_cases h : l≤a+a
  · rw [min_eq_left h] at near
    obtain ⟨c,hc,ex⟩ := ox
    obtain ⟨q,dq,e⟩ := DJet.correct (g:=-(y*z*half y z)) ln c hc ex
      (by rw [←sub_eq_add_neg];exact near)
    exact ⟨q,y,z,dq,by simp,by simp,by rw [F,sub_eq_add_neg];exact e⟩
  have t := match_forced ox p.low p.tie p.high ln p.bn (by rwa [←p.eq])
  rw [min_eq_right (by omega : a+a≤l)] at near
  have ab : a<b := by omega
  have bn := p.bn
  have ux := (scale p.low x).mpr (ox.dvd.mpr (by omega))
  have lo := p.low
  have hi := p.high
  have tie := p.tie
  rcases p.labels with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩ <;> rw [e] at lo ux <;> rw [g] at hi
  · rw [f] at tie
    have h1 : X^(a+1) ∣ y+z := Boundary.half_dvd.mp (hi.dvd.mpr ab)
    obtain ⟨zz,dz,d⟩ := Deep.correctZ lo tie (by omega : a<n) h1 ux near
    exact ⟨x,y,zz,by simp,by simp,dz,d⟩
  · obtain ⟨zz,dz,d⟩ := reflect lo hi ab bn ux near
    exact ⟨x,y,zz,by simp,by simp,dz,d⟩
  have swap (y z : k⟦X⟧) : F x y z=F x z y := by unfold F half;ring
  obtain ⟨yy,dy,d⟩ := reflect lo hi ab bn ux (by rwa [swap])
  exact ⟨x,yy,z,by simp,dy,by simp,by rw [swap,d]⟩

theorem exactness (p : Pair n a b y z u v w) (ox : DJet.Val x l) (ln : l<n) :
    (Lifts n x y z ↔ X^(n+min l (a+a)) ∣ F x y z) ∧
    (∀ j, Reaches n j x y z ↔ X^j ∣ F x y z ∨ Lifts n x y z) := by
  have na := p.ab.trans p.bn.le
  have keep {j : ℕ} (hj : j≤n+min l (a+a)) (hj' : Reaches n j x y z) : X^j ∣ F x y z := by
    obtain ⟨xx,yy,zz,dx,dy,dz,q⟩ := hj'
    have t := changeF (ox.dvd.mpr (min_le_left l (a+a))) p.bounds.1 p.bounds.2 na
      (by omega) (by omega) dx dy dz
    simpa using dvd_sub q (dvd_trans (pow_dvd_pow _ hj) t)
  have allj (h : Lifts n x y z) (j : ℕ) : Reaches n j x y z := by
    obtain ⟨xx,yy,zz,dx,dy,dz,t⟩ := h
    exact ⟨xx,yy,zz,dx,dy,dz,by rw [t];apply dvd_zero⟩
  refine ⟨⟨fun h => keep le_rfl (allj h _),repair p ox ln⟩,?_⟩
  intro j
  constructor
  · intro h
    by_cases t : j≤n+min l (a+a)
    · exact Or.inl (keep t h)
    obtain ⟨xx,yy,zz,dx,dy,dz,q⟩ := h
    exact Or.inr (repair p ox ln (keep le_rfl
      ⟨xx,yy,zz,dx,dy,dz,dvd_trans (pow_dvd_pow _ (by omega)) q⟩))
  rintro (d|h)
  · exact ⟨x,y,z,by simp,by simp,by simp,d⟩
  exact allj h j

theorem mismatched (p : Pair n a b y z u v w) (ox : DJet.Val x l) (ln : l<n)
    (ne : l+l≠a+a+b) :
    ¬ Lifts n x y z ∧ (∀ j, Reaches n j x y z ↔ j≤min (l+l) (a+a+b)) := by
  obtain ⟨t,q⟩ := exactness p ox ln
  have bad : ¬ Lifts n x y z := by
    intro h
    apply ne
    exact match_forced ox p.low p.tie p.high ln p.bn (by rw [←p.eq];exact t.mp h)
  refine ⟨bad,fun j => ?_⟩
  rw [q,or_iff_left bad,p.eq,residual,(mismatch ox ((p.low.mul p.tie).mul p.high) ne).dvd]

end
end DFour.AllVisible

namespace DFour.AllVisible
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

variable [NeZero (2:k)]

/-- Complete visible regime. Select a tied lowest-order pair (u,v) and
its remaining label w. Neither l nor b occurs in the diagram tests. -/
theorem detector (p : Pair n a b y z u v w) (ox : DJet.Val x l) (ln : l<n)
    (jet : X^n ∣ F x y z) (h : Stats n x u v w r i s) :
    (Lifts n x y z ↔ Good a r i s) ∧
    (∀ j, Reaches n j x y z ↔ j≤n+(r+r-i) ∨ Good a r i s) ∧
    (¬Lifts n x y z → DJet.Val (F x y z) (n+(r+r-i))) := by
  obtain ⟨t,fin⟩ := exactness p ox ln
  rw [p.eq] at jet
  obtain ⟨m,d⟩ := exists_gap a l jet
  obtain ⟨_,read⟩ := read_depth ox p.low p.tie p.high p.ab ln.le p.bn.le h d
  have ok := score ox p.low p.tie p.high p.ab ln p.bn h d
  have dist : r+r-i=m := by omega
  obtain ⟨ml,ma,g,last⟩ := d
  rw [←p.eq] at g last
  have arc : Lifts n x y z ↔ Good a r i s := by
    rw [t,ok]
    constructor
    · intro u
      by_contra bad
      exact last (by omega) (by omega)
        (dvd_trans (pow_dvd_pow _ (by omega : n+(m+1)≤n+min l (a+a))) u)
    rintro rfl;exact g
  rw [dist]
  have err (bad : ¬ Lifts n x y z) : DJet.Val (F x y z) (n+m) := by
    have ne := mt (arc.trans ok).mpr bad
    obtain ⟨q,lt,oq⟩ := DJet.truncated (last (by omega) (by omega))
    have := oq.dvd.mp g
    rwa [show n+m=q by omega]
  refine ⟨arc,fun j => ?_,err⟩
  rw [fin,←arc]
  by_cases f : Lifts n x y z
  · simp [f]
  rw [(err f).dvd]

theorem tied_low (p : Pair n a a y z u v w) (ox : DJet.Val x l) (ln : l<n) :
    Lifts n x y z ↔ X^(n+l) ∣ F x y z := by
  constructor
  · intro h
    have g := (exactness p ox ln).1.mp h
    have e := match_forced ox p.low p.tie p.high ln p.bn (by rwa [←p.eq])
    rwa [min_eq_left (by omega : l≤a+a)] at g
  intro h
  exact repair p ox ln (dvd_trans (pow_dvd_pow _ (by omega)) h)

theorem length_from_pair {c : ℕ} (oy : DJet.Val y a) (oz : DJet.Val z b)
    (oh : DJet.Val (half y z) c) (an : a<n) (bn : b<n) (cn : c<n)
    (ox : DJet.Val x l) (ln : l<n) (jet : X^n ∣ F x y z) :
    ∃ u v w r i s, Pair n (min a b) (max a (max b c)) y z u v w ∧
      Stats n x u v w r i s ∧
      (Lifts n x y z ↔ Good (min a b) r i s) ∧
      (∀ j, Reaches n j x y z ↔ j≤n+(r+r-i) ∨ Good (min a b) r i s) := by
  obtain ⟨u,v,w,p⟩ := choose_pair oy oz oh an bn cn
  obtain ⟨r,i,s,h⟩ := measured p.low p.high n x v
  obtain ⟨e,f,_⟩ := detector p ox ln jet h
  exact ⟨u,v,w,r,i,s,p,h,e,f⟩

end
end DFour.AllVisible

namespace DFour.AllVisible
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

/-- In characteristic three both partials vanish at y=z. The good
representative has exact error order 9, the bad one stops at 8. -/
theorem ternary (k : Type*) [Field k] [NeZero (2:k)] [CharP k 3] :
    let t : k⟦X⟧ := X
    let y := t^2*(1+t)
    let x := t^3
    let q := t^3*(1+t^2)
    y*(y+y+y)=0 ∧ F x y y= -t^9 ∧ DJet.Val (F q y y) 8 ∧
    (∃ xx, X^6 ∣ xx-x ∧ F xx y y=0) ∧
    ¬Lifts 6 q y y ∧ (∀ j, Reaches 6 j q y y ↔ j≤8) := by
  intro t y x q
  have z3 : (3:k⟦X⟧)=0 := by
    have h := congrArg (C k) (show (3:k)=0 from by
      simpa using (CharP.cast_eq_zero k 3))
    rwa [map_ofNat,map_zero] at h
  have h : half y y=y := by
    have two := inv2 (k:=k)
    rw [map_ofNat] at two
    unfold half;linear_combination y*two
  have prod : y*y*half y y=t^6+t^9 := by
    rw [h];unfold y;linear_combination (t^7+t^8)*z3
  have err : F x y y= -t^9 := by rw [F,prod];unfold x;ring
  have bad : DJet.Val (F q y y) 8 := by
    refine ⟨2-t+t^2,by rw [isUnit_iff_constantCoeff];simp [t,map_ofNat,NeZero.ne (2:k)],?_⟩
    rw [F,prod];unfold q;ring
  have oy : DJet.Val y 2 := ⟨1+t,by rw [isUnit_iff_constantCoeff];simp [t],rfl⟩
  have oq : DJet.Val q 3 := ⟨1+t^2,by rw [isUnit_iff_constantCoeff];simp [t],rfl⟩
  have p : Pair 6 2 2 y y y y (half y y) :=
    ⟨oy,oy,by rw [h];exact oy,le_rfl,by decide,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have no : ¬Lifts 6 q y y := by
    rw [tied_low p oq (by decide),bad.dvd];decide
  refine ⟨by linear_combination y^2*z3,err,bad,?_,no,?_⟩
  · have ok : X^(6+3) ∣ F x y y := by rw [err,dvd_neg]
    obtain ⟨xx,d,e⟩ := DJet.correct (g:=-(y*y*half y y)) (x:=x) (by decide : 3<6)
      1 isUnit_one (by simp [t,x]) (by rw [←sub_eq_add_neg];exact ok)
    exact ⟨xx,d,by rw [F,sub_eq_add_neg];exact e⟩
  intro j
  rw [(exactness p oq (by decide)).2,bad.dvd,or_iff_left no]

end
end DFour.AllVisible

namespace DFour.AllVisible
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

variable [NeZero (2:k)]

theorem diag (y : k⟦X⟧) : half y y=y := by
  have two := inv2 (k:=k)
  rw [map_ofNat] at two
  unfold half;linear_combination y*two

/-- Without the centering bit the zero diagrams do not distinguish
a smooth unit jet from a centered failure. The same pair is used. -/
theorem zero_collision (k : Type*) [Field k] [NeZero (2:k)] :
    let t : k⟦X⟧ := X
    t^2 ∣ F 1 1 1 ∧ t^2 ∣ F t t t ∧
    Boundary.Erased 2 (1:k⟦X⟧) 1 1 ∧ Boundary.Erased 2 t t t ∧
    Lifts 2 (1:k⟦X⟧) 1 1 ∧ ¬Lifts 2 t t t ∧ (∀ j, Reaches 2 j t t t ↔ j≤2) := by
  intro t
  have ot : DJet.Val t 1 := by simpa [t] using (DJet.Val.power (k:=k) 1)
  have p : Pair 2 1 1 t t t t (half t t) :=
    ⟨ot,ot,by rw [diag];exact ot,le_rfl,by decide,Or.inl ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨no,d⟩ := mismatched p ot (by decide) (by decide)
  have eq : F (1:k⟦X⟧) 1 1=0 := by rw [F,diag];ring
  have unit : Boundary.Reads 2 (1:k⟦X⟧) 1 (1*1) 0 := by
    intro m
    have o : DJet.Val (1:k⟦X⟧) 0 := by simpa using (DJet.Val.power (k:=k) 0)
    refine iff_of_true ?_ (Nat.zero_le _)
    intro v
    have h := cap o 2 1 (1*1)
    simp only [Short,pow_zero,map_one,one_smul] at h
    rw [h v,smul_zero]
  have low : Boundary.Reads 2 t t (t*t) 0 := by
    have h := Boundary.exponent (Boundary.visible ot (by decide : 1≤2))
      (Boundary.visible ot (by decide : 1≤2)) ((ot.mul ot).dvd.mpr (by decide))
    intro m
    rw [Boundary.transpose_short]
    exact h m
  refine ⟨by rw [eq];apply dvd_zero,?_,?_,?_,⟨1,1,1,by simp,by simp,by simp,eq⟩,no,d⟩
  · rw [F,diag,sq]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left (dvd_refl _) _)
  · rw [Boundary.Erased,diag];exact ⟨Boundary.dead unit,Boundary.dead unit,Boundary.dead unit⟩
  · rw [Boundary.Erased,diag];exact ⟨Boundary.dead low,Boundary.dead low,Boundary.dead low⟩

end
end DFour.AllVisible

#print axioms DFour.AllVisible.level
#print axioms DFour.AllVisible.cap
#print axioms DFour.AllVisible.measured
#print axioms DFour.AllVisible.limits
#print axioms DFour.AllVisible.bottom
#print axioms DFour.AllVisible.wide
#print axioms DFour.AllVisible.witness
#print axioms DFour.AllVisible.exists_gap
#print axioms DFour.AllVisible.mismatch
#print axioms DFour.AllVisible.match_forced
#print axioms DFour.AllVisible.high_floor
#print axioms DFour.AllVisible.read_depth
#print axioms DFour.AllVisible.score
#print axioms DFour.AllVisible.Pair.eq
#print axioms DFour.AllVisible.Pair.bounds
#print axioms DFour.AllVisible.half_low
#print axioms DFour.AllVisible.choose_pair
#print axioms DFour.AllVisible.reflect
#print axioms DFour.AllVisible.repair
#print axioms DFour.AllVisible.exactness
#print axioms DFour.AllVisible.mismatched
#print axioms DFour.AllVisible.detector
#print axioms DFour.AllVisible.tied_low
#print axioms DFour.AllVisible.length_from_pair
#print axioms DFour.AllVisible.ternary
#print axioms DFour.AllVisible.diag
#print axioms DFour.AllVisible.zero_collision
