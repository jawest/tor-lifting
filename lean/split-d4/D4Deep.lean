import D4Orders
namespace DFour.Deep
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {a l n m j s : ℕ} {x y z : k⟦X⟧}

variable [NeZero (2:k)]
def center (y : k⟦X⟧) := C k ((2:k)⁻¹)*y

theorem square_id {q : k⟦X⟧} (hx : x=y*q) (z : k⟦X⟧) :
    y*((z+center y)^2+(-(center y)^2-2*q*x))= -2*F x y z := by
  have i := inv2 (k:=k)
  rw [map_ofNat] at i
  unfold center F half
  rw [hx]
  linear_combination -y*z^2*i

/-- Complete the square in z. The right hand side of the square correction
is integral since y divides x. -/
theorem correctZ (oy : DJet.Val y a) (oz : DJet.Val z a) (ln : a<n)
    (cancelled : X^(a+1) ∣ y+z) (yx : y ∣ x) (near : X^(n+(a+a)) ∣ F x y z) :
    ∃ zz, X^n ∣ zz-z ∧ F x y zz=0 := by
  obtain ⟨q,hq⟩ := yx
  have ov := oz.close (by omega : a<a+1) (g:=(y+z)+z) (by simpa using cancelled)
  have ci : DJet.Val (C k ((2:k)⁻¹)) 0 :=
    ⟨C k ((2:k)⁻¹),by rw [isUnit_iff_constantCoeff];simp [NeZero.ne (2:k)],by rw [pow_zero,one_mul]⟩
  have i := inv2 (k:=k)
  rw [map_ofNat] at i
  have ow : DJet.Val (z+center y) a := by
    rw [show z+center y=C k ((2:k)⁻¹)*((y+z)+z) by
      unfold center;linear_combination -z*i]
    simpa only [zero_add] using ci.mul ov
  let g := -(center y)^2-2*q*x
  have cond : X^(n+a) ∣ (z+center y)^2+g := by
    rw [←cancel oy,show a+(n+a)=n+(a+a) by omega]
    unfold g
    rw [square_id hq]
    exact dvd_mul_of_dvd_right near _
  obtain ⟨u,hu,hw⟩ := ow
  obtain ⟨w,dw,e⟩ := DJet.correct ln u hu hw cond
  refine ⟨w-center y,by rw [show w-center y-z=w-(z+center y) by ring];exact dw,?_⟩
  have t := square_id hq (w-center y)
  rw [sub_add_cancel,e,mul_zero] at t
  exact (mul_eq_zero.mp t.symm).resolve_left (neg_ne_zero.mpr
    (by intro hz;have bad := i;rw [hz,zero_mul] at bad;exact zero_ne_one bad))

end
end DFour.Deep

namespace DFour.Deep
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {a l n m j s : ℕ} {x y z : k⟦X⟧}

def Killed (n m : ℕ) (x y z : k⟦X⟧) :=
  Short (cut n x) (cut n y) (cut n (z*half y z)) (cut n (X^m))

/-- Least exponents for the source and image, including zero exponent
for a zero module. -/
def Sizes (n : ℕ) (x y z : k⟦X⟧) (e f : ℕ) :=
  (∀ m, Killed n m x y z ↔ e≤m) ∧ (∀ m, Orders.Test n m x y z ↔ f≤m)

theorem first (P : ℕ → Prop) (ha : P a)
    (up : ∀ i j, i≤j → P i → P j) : ∃ e, ∀ m, P m ↔ e≤m := by
  classical
  have ok : ∃ i, P i := ⟨a,ha⟩
  exact ⟨Nat.find ok,fun m => ⟨Nat.find_min' ok,fun h => up _ m h (Nat.find_spec ok)⟩⟩

theorem source_cap (oy : DJet.Val y a) (n : ℕ) (x z : k⟦X⟧) :
    Killed n a x y z := by
  obtain ⟨r,hr⟩ := map_dvd (cut n) ((scale oy (X^a)).mpr (dvd_refl _))
  rw [Killed,short_iff]
  intro v hv
  have i : -(cut n y)*v.1+cut n x*v.2=0 := congrArg Prod.snd hv
  refine ⟨(v.2*r,0),?_⟩
  apply Prod.ext
  · change cut n x*(v.2*r)+cut n (z*half y z)*0=cut n (X^a)*v.1
    rw [hr];linear_combination r*i
  · change cut n y*(v.2*r)+cut n x*0=cut n (X^a)*v.2
    rw [hr];ring

theorem size_le (t : Killed n m x y z) : Orders.Test n m x y z := by
  rw [Killed,map_mul] at t
  intro v
  rw [←map_smul,t v,map_zero]

theorem sizes (oy : DJet.Val y a) (n : ℕ) (x z : k⟦X⟧) :
    ∃ e f, Sizes n x y z e f := by
  have t := source_cap oy n x z
  obtain ⟨e,he⟩ := first (fun m => Killed n m x y z) t (by
    intro i j hij h v
    obtain ⟨r,hr⟩ := map_dvd (cut n) (pow_dvd_pow (X:k⟦X⟧) hij)
    rw [hr,mul_comm _ r,mul_smul,h v,smul_zero])
  obtain ⟨f,hf⟩ := first (fun m => Orders.Test n m x y z) (size_le t) (by
    intro i j hij h v
    obtain ⟨r,hr⟩ := map_dvd (cut n) (pow_dvd_pow (X:k⟦X⟧) hij)
    rw [hr,mul_comm _ r,mul_smul,h v,smul_zero])
  exact ⟨e,f,he,hf⟩

variable {e f : ℕ}

theorem bounds (oy : DJet.Val y a) (h : Sizes n x y z e f) : f≤e ∧ e≤a :=
  ⟨(h.2 _).mp (size_le ((h.1 e).mpr le_rfl)),(h.1 _).mp (source_cap oy n x z)⟩

def depth (a e f : ℕ) := if e<a then e else a+a-f

theorem precision (ox : DJet.Val x l) (oy : DJet.Val y a) (oz : DJet.Val z a)
    (lo : a+a≤l) (hi : l<n) (jet : X^n ∣ F x y z)
    (h : Sizes n x y z e f) (r : m≤a+a) :
    X^(n+m) ∣ F x y z ↔ m≤depth a e f := by
  obtain ⟨le,cap⟩ := bounds oy h
  have small (j : ℕ) (hj : j≤a) : X^(n+j) ∣ F x y z ↔ j≤e := by
    by_cases z0 : j=0
    · subst j; simp [jet]
    have t := endpoint (g:=z*half y z) oy ((scale oy x).mpr (ox.dvd.mpr (by omega)))
      (by omega : a≤n) (by omega : 0<j) hj
    rw [←mul_assoc] at t
    rw [F,←t,Width]
    change (¬Killed n (j-1) x y z) ↔ _
    rw [h.1];omega
  unfold depth
  by_cases hm : m≤a
  · rw [small m hm];split <;> omega
  by_cases ha : e<a
  · rw [if_pos ha]
    exact ⟨fun t => (not_le.mpr ha ((small a le_rfl).mp
      (dvd_trans (pow_dvd_pow _ (by omega)) t))).elim,fun H => by omega⟩
  have start := (small a le_rfl).mpr (by omega)
  have t := level ox oy oz hi (by omega : max a a≤m) (by omega) r (by simpa using start)
  rw [if_neg ha,←t,h.2];omega

end
end DFour.Deep

namespace DFour.Deep
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {a l n m j s : ℕ} {x y z : k⟦X⟧}

variable [NeZero (2:k)] {e f : ℕ}

theorem criterion (ox : DJet.Val x l) (oy : DJet.Val y a) (oz : DJet.Val z a)
    (lo : a+a≤l) (hi : l<n) (hc : X^(a+1) ∣ y+z) (jet : X^n ∣ F x y z)
    (h : Sizes n x y z e f) :
    (Lifts n x y z ↔ e=a ∧ f=0) ∧
    (Lifts n x y z ↔ ∃ zz, X^n ∣ zz-z ∧ F x y zz=0) ∧
    (Lifts n x y z ↔ X^(n+(a+a)) ∣ F x y z) ∧
    (∀ j, Reaches n j x y z ↔ j≤n+depth a e f ∨ (e=a ∧ f=0)) ∧
    (¬ Lifts n x y z → DJet.Val (F x y z) (n+depth a e f)) := by
  obtain ⟨le,cap⟩ := bounds oy h
  have keep {j : ℕ} (hj : j≤n+(a+a)) : Reaches n j x y z ↔ X^j ∣ F x y z := by
    refine ⟨?_,fun u => ⟨x,y,z,by simp,by simp,by simp,u⟩⟩
    rintro ⟨xx,yy,zz,dx,dy,dz,u⟩
    have t := changeF (ox.dvd.mpr lo) (oy.dvd.mpr le_rfl) (oz.dvd.mpr le_rfl)
      (by omega : a≤n) (by omega) le_rfl dx dy dz
    simpa using dvd_sub u (dvd_trans (pow_dvd_pow _ hj) t)
  have allj (u : Lifts n x y z) (j : ℕ) : Reaches n j x y z := by
    obtain ⟨xx,yy,zz,dx,dy,dz,t⟩ := u
    exact ⟨xx,yy,zz,dx,dy,dz,by rw [t];apply dvd_zero⟩
  have last : X^(n+(a+a)) ∣ F x y z ↔ e=a ∧ f=0 := by
    rw [precision ox oy oz lo hi jet h le_rfl]
    unfold depth;split <;> omega
  have zonly : X^(n+(a+a)) ∣ F x y z → ∃ zz, X^n ∣ zz-z ∧ F x y zz=0 :=
    correctZ oy oz (by omega) hc ((scale oy x).mpr (ox.dvd.mpr (by omega)))
  have yes : (∃ zz, X^n ∣ zz-z ∧ F x y zz=0) → Lifts n x y z := by
    rintro ⟨zz,dz,t⟩; exact ⟨x,y,zz,by simp,by simp,dz,t⟩
  have lift : Lifts n x y z ↔ X^(n+(a+a)) ∣ F x y z :=
    ⟨fun u => (keep le_rfl).mp (allj u _),fun u => yes (zonly u)⟩
  have bad (u : ¬ Lifts n x y z) : DJet.Val (F x y z) (n+depth a e f) := by
    obtain ⟨i,lt,oi⟩ := DJet.truncated (mt lift.mpr u)
    have ni := oi.dvd.mp jet
    have w := precision ox oy oz lo hi jet h (m:=i-n) (by omega)
    have w' := precision ox oy oz lo hi jet h (m:=i-n+1) (by omega)
    rw [oi.dvd] at w w'
    rwa [show n+depth a e f=i by omega]
  refine ⟨lift.trans last,⟨fun u => zonly (lift.mp u),yes⟩,lift,?_,bad⟩
  intro j
  by_cases u : Lifts n x y z
  · exact iff_of_true (allj u j) (Or.inr (last.mp (lift.mp u)))
  have v := bad u
  have neg := mt (lift.trans last).mpr u
  rw [or_iff_left neg]
  refine ⟨?_,fun b => ⟨x,y,z,by simp,by simp,by simp,v.dvd.mpr b⟩⟩
  intro r
  by_cases hj : j≤n+(a+a)
  · exact v.dvd.mp ((keep hj).mp r)
  obtain ⟨xx,yy,zz,dx,dy,dz,t⟩ := r
  exact (u (lift.mpr ((keep le_rfl).mp
    ⟨xx,yy,zz,dx,dy,dz,dvd_trans (pow_dvd_pow _ (by omega)) t⟩))).elim


end
end DFour.Deep

namespace DFour.Deep
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {a l n m j s : ℕ} {x y z : k⟦X⟧}

theorem divided (ox : X^(a+a) ∣ x) (oy : DJet.Val y a) (oz : DJet.Val z a) :
    ∃ p, F x y z = y*z*p ∧ X^a ∣ p := by
  have d := dvd_trans (pow_dvd_pow (X:k⟦X⟧) (show a≤a+a by omega)) ox
  obtain ⟨u,hu⟩ := (scale oy x).mpr d
  obtain ⟨v,hv⟩ := (scale oz x).mpr d
  refine ⟨u*v-half y z,?_,dvd_sub (dvd_mul_of_dvd_left ((cancel oy u a).mp
    (by rw [←hu]; exact ox)) v) (dvd_mul_of_dvd_right
      (dvd_add (oy.dvd.mpr le_rfl) (oz.dvd.mpr le_rfl)) _)⟩
  rw [F,sq,show x*x=y*u*(z*v) from congrArg₂ (·*·) hu hv]
  ring

/-- Division takes place before cutting, with the same representatives used
for numerator and denominator. Even the quotient mod X^n is canonical. -/
theorem independent {xx yy zz p q : k⟦X⟧} (ox : X^(a+a) ∣ x)
    (oy : DJet.Val y a) (oz : DJet.Val z a) (hi : a+a<n)
    (dx : X^n ∣ xx-x) (dy : X^n ∣ yy-y) (dz : X^n ∣ zz-z)
    (hp : F x y z=y*z*p) (hq : F xx yy zz=yy*zz*q) :
    cut n p=cut n q := by
  obtain ⟨u,hu,du⟩ := divided ox oy oz
  have dp : X^a ∣ p := by
    have e : p=u := mul_left_cancel₀ (show y*z≠0 from by
      intro h;have k' := (oy.mul oz).dvd (N:=a+a+1)
      rw [h] at k';have b := k'.mp (dvd_zero _);omega) (hp.symm.trans hu)
    rwa [e]
  have f := changeF ox (oy.dvd.mpr le_rfl) (oz.dvd.mpr le_rfl) (by omega) (by omega)
    le_rfl dx dy dz
  have t : X^(n+(a+a)) ∣ (yy*zz-y*z)*p := by
    rw [show yy*zz-y*z=(yy-y)*zz+(zz-z)*y by ring,←add_assoc,pow_add,pow_add]
    exact mul_dvd_mul (dvd_add (mul_dvd_mul dy
      ((oz.close (by omega) dz).dvd.mpr le_rfl)) (mul_dvd_mul dz (oy.dvd.mpr le_rfl))) dp
  rw [←sub_eq_zero,←map_sub,null_iff,←cancel
    ((oy.close (by omega) dy).mul (oz.close (by omega) dz)),add_comm (a+a) n]
  rw [show yy*zz*(p-q)=(yy*zz-y*z)*p-(F xx yy zz-F x y z) by rw [hp,hq];ring]
  exact dvd_sub t f

theorem normalized {U V H W : k⟦X⟧} (sn : s+s<n) (ex : x=X^(a+s)*W)
    (ey : y=X^a*U) (ez : z=X^a*V) (eh : y+z=X^(s+s)*H) :
    X^(n+(a+a)) ∣ F x y z ↔ X^(n-(s+s)) ∣ W^2-U*V*C k ((2:k)⁻¹)*H := by
  have fac : F x y z=X^(a+a+(s+s))*(W^2-U*V*C k ((2:k)⁻¹)*H) := by
    rw [F,half,eh,ex,ey,ez]
    simp only [pow_add]
    ring
  rw [fac,show n+(a+a)=a+a+(s+s)+(n-(s+s)) by omega]
  exact cancel (DJet.Val.power _) _ _

theorem derivative (U V Q : k⟦X⟧) (ey : y=X^a*U) (ez : z=X^a*V) (an : a<n) :
    F x y (z+X^n*Q)-F x y z =
      X^(n+(a+a))*(-C k ((2:k)⁻¹)*U*Q*(U+V+V+X^(n-a)*Q)) := by
  unfold F half
  rw [ey,ez,pow_add,pow_add,show (X:k⟦X⟧)^n=X^a*X^(n-a) by rw [←pow_add,Nat.add_sub_of_le an.le]]
  ring

end
end DFour.Deep

namespace DFour.Deep
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {a l n m j s : ℕ} {x y z : k⟦X⟧}

variable [NeZero (2:k)] {e f : ℕ}

omit [NeZero (2:k)] in
theorem zero_test (h : Sizes n x y z e f) :
    onH (cut n x) (cut n y) (cut n z) (cut n (half y z))=0 ↔ f=0 := by
  rw [←Nat.le_zero,←h.2]
  simp only [Orders.Test,Invisible,pow_zero,map_one,one_smul]
  exact ⟨fun u v => by rw [u];rfl,fun u => LinearMap.ext u⟩

theorem cancellation_test {U V W H : k⟦X⟧} (lt : a<s) (sn : s+s<n)
    (ex : x=X^(a+s)*W) (ey : y=X^a*U) (ez : z=X^a*V) (eh : y+z=X^(s+s)*H)
    (u : IsUnit U) (v : IsUnit V) (w : IsUnit W) (jet : X^n ∣ F x y z)
    (h : Sizes n x y z e f) :
    (Lifts n x y z ↔ e=a ∧ onH (cut n x) (cut n y) (cut n z) (cut n (half y z))=0) ∧
    ((∃ zz, X^n ∣ zz-z ∧ F x y zz=0) ↔
       X^(n-(s+s)) ∣ W^2-U*V*C k ((2:k)⁻¹)*H) ∧
    (¬ Lifts n x y z → ∀ j, Reaches n j x y z ↔ j≤n+depth a e f) := by
  have cc : X^(a+1) ∣ y+z := dvd_trans (pow_dvd_pow _ (by omega : a+1≤s+s)) ⟨H,eh⟩
  obtain ⟨b,c,d,r,_⟩ := criterion (a:=a) (l:=a+s) ⟨W,w,ex⟩ ⟨U,u,ey⟩ ⟨V,v,ez⟩
    (by omega) (by omega) cc jet h
  exact ⟨by rw [zero_test h];exact b,c.symm.trans (d.trans (normalized sn ex ey ez eh)),
    fun bad j => (r j).trans (or_iff_left (mt b.mpr bad))⟩

/-- A surviving error at order 11. Holding y and z fixed, even precision 12 is
impossible, though varying only z gives a formal solution. -/
theorem rescue (k : Type*) [Field k] [NeZero (2:k)] :
    let r : k⟦X⟧ := X^5*(1+X)
    let b : k⟦X⟧ := X^2
    let c : k⟦X⟧ := -X^2-2*X^6
    DJet.Val (F r b c) 11 ∧ Sizes 7 r b c 2 0 ∧
    (∃ zz, X^7 ∣ zz-c ∧ F r b zz=0) ∧
    ∀ xx, X^7 ∣ xx-r → ¬ X^12 ∣ F xx b c := by
  intro r b c
  have oh : half b c = -X^6 := by
    have i := inv2 (k:=k)
    rw [map_ofNat] at i
    unfold half b c
    linear_combination -X^6*i
  have ox : DJet.Val r 5 := ⟨1+X,by rw [isUnit_iff_constantCoeff];simp,rfl⟩
  have oy : DJet.Val b 2 := DJet.Val.power 2
  have oz : DJet.Val c 2 := ⟨-1-2*X^4,by rw [isUnit_iff_constantCoeff];simp,by unfold c;ring⟩
  have t : DJet.Val (F r b c) 11 := by
    refine ⟨2+X-2*X^3,by rw [isUnit_iff_constantCoeff];simp [map_ofNat,NeZero.ne (2:k)],?_⟩
    rw [F,oh];unfold r b c;ring
  obtain ⟨e,f,h⟩ := sizes oy 7 r c
  obtain ⟨d,hz,dv,_⟩ := criterion ox oy oz (by decide) (by decide)
    (show X^(2+1) ∣ b+c from ⟨-2*X^3,by unfold b c;ring⟩)
    (t.dvd.mpr (by decide : 7≤11)) h
  have good := dv.mpr (t.dvd.mpr (by decide))
  obtain ⟨rfl,rfl⟩ := d.mp good
  refine ⟨t,h,hz.mp good,?_⟩
  intro xx dx hd
  have su : X^5 ∣ xx+r := dvd_add ((ox.close (by decide) dx).dvd.mpr le_rfl) (ox.dvd.mpr le_rfl)
  have ch : X^12 ∣ F xx b c-F r b c := by
    rw [show F xx b c-F r b c=(xx-r)*(xx+r) by unfold F;ring,
      show 12=7+5 by decide,pow_add]
    exact mul_dvd_mul dx su
  have false12 : 12≤11 := t.dvd.mp (by simpa using dvd_sub hd ch)
  omega

end
end DFour.Deep


#print axioms DFour.Deep.square_id
#print axioms DFour.Deep.correctZ
#print axioms DFour.Deep.first
#print axioms DFour.Deep.source_cap
#print axioms DFour.Deep.size_le
#print axioms DFour.Deep.sizes
#print axioms DFour.Deep.bounds
#print axioms DFour.Deep.precision
#print axioms DFour.Deep.criterion
#print axioms DFour.Deep.divided
#print axioms DFour.Deep.independent
#print axioms DFour.Deep.normalized
#print axioms DFour.Deep.derivative
#print axioms DFour.Deep.zero_test
#print axioms DFour.Deep.cancellation_test
#print axioms DFour.Deep.rescue
