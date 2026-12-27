import D4Arrow
import DRoot

/-!
Split D4, unequal orders, cancellation and an invisible-x obstruction.
Detection uses actual first homology of the specialized resolutions from
D4Arrow. The visible order labels are supplied. See detection, unequal,
cancellation, together, sharp, foil, minimal.
-/
namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

theorem matrix_test {x y z h t A B : R} (u : x=y*A) (v : x=z*B)
    (left : z*(h-A*B)=0) (right : y*(h-A*B)=0)
    (ty : y ∣ t*B) (tz : z ∣ t*A) (tail : ∀ p, y*p=0 → z ∣ t*p) :
    Invisible x y z h t ↔ t*(h-A*B)=0 := by
  rw [Invisible,killed]
  constructor
  · intro test
    have cyc : d x y (z*h) (A,1)=0 := by
      apply Prod.ext
      · change x*A+ -(z*h)*1=0
        rw [v];linear_combination -left
      · change -y*A+x*1=0
        rw [u];ring
    obtain ⟨w,hw⟩ := test _ cyc
    have p : x*w.1+y*h*w.2=t*(0*A+h*1) := congrArg Prod.fst hw
    have q : z*w.1+x*w.2=t*(1*A+0*1) := congrArg Prod.snd hw
    linear_combination -p+B*q + w.1*v + w.2*right - B*w.2*u
  intro ok w hw
  have p : y*(w.1-A*w.2)=0 := by
    have e : -y*w.1+x*w.2=0 := congrArg Prod.snd hw
    linear_combination -e + w.2*u
  obtain ⟨j,hj⟩ := tz
  obtain ⟨q,hq⟩ := tail _ p
  obtain ⟨i,hi⟩ := ty
  have e2 : z*(j*w.2+q)=t*w.1 := by linear_combination -hq-w.2*hj
  have et : t*B*(w.1-A*w.2)=0 := by rw [hi,mul_right_comm,p,zero_mul]
  refine ⟨(j*w.2+q,0),?_⟩
  apply Prod.ext
  · change x*(j*w.2+q)+y*h*0=t*(0*w.1+h*w.2)
    linear_combination (j*w.2+q)*v + B*e2 + et - w.2*ok
  · change z*(j*w.2+q)+x*0=t*(1*w.1+0*w.2)
    simpa using e2

abbrev ModT (k : Type*) [Field k] (n : ℕ) := k⟦X⟧ ⧸ (Ideal.span {X^n} : Ideal k⟦X⟧)
def cut (n : ℕ) : k⟦X⟧ →+* ModT k n := Ideal.Quotient.mk _

theorem null_iff (u : k⟦X⟧) : cut n u=0 ↔ X^n ∣ u :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem cancel (p : DJet.Val y a) (u : k⟦X⟧) (j : ℕ) :
    X^(a+j) ∣ y*u ↔ X^j ∣ u := by
  obtain ⟨v,hv,rfl⟩ := p
  rw [pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero a X_ne_zero)]
  exact ⟨fun h => dvd_trans h (by simpa using mul_dvd_mul (show v ∣ 1 from hv.dvd) (dvd_refl u)),fun h => dvd_mul_of_dvd_right h v⟩

theorem scale (p : DJet.Val y a) (u : k⟦X⟧) :
    y ∣ u ↔ X^a ∣ u := by
  obtain ⟨v,hv,rfl⟩ := p
  exact ⟨dvd_trans (dvd_mul_right _ _), dvd_trans (by simpa using mul_dvd_mul (dvd_refl (X^a)) (show v ∣ 1 from hv.dvd))⟩

theorem through (p : DJet.Val y a) (q : DJet.Val z b) (hn : a≤n) (hr : a+b≤r+n) :
    ∀ w : ModT k n, cut n y*w=0 → cut n z ∣ cut n (X^r)*w := by
  intro w hw
  obtain ⟨u,rfl⟩ := (show Function.Surjective (cut (k:=k) n) from Ideal.Quotient.mk_surjective) w
  rw [← map_mul,null_iff] at hw
  have du := (cancel p u (n-a)).mp (by rwa [Nat.add_sub_of_le hn])
  rw [←map_mul]
  apply map_dvd
  rw [scale q]
  apply dvd_trans (pow_dvd_pow (X:k⟦X⟧) (show b≤r+(n-a) by omega))
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) du

end
end DFour.Orders

namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

def half (y z : k⟦X⟧) := C k ((2:k)⁻¹)*(y+z)
def F (x y z : k⟦X⟧) := x^2-y*z*half y z
def Test (n r : ℕ) (x y z : k⟦X⟧) :=
  Invisible (cut n x) (cut n y) (cut n z) (cut n (half y z)) (cut n (X^r))

theorem level (ox : DJet.Val x l) (oy : DJet.Val y a) (oz : DJet.Val z b)
    (hn : l<n) (hm : max a b ≤ m) (ml : m≤l) (bound : m≤a+b)
    (start : X^(n+max a b) ∣ F x y z) :
    Test n (a+b-m) x y z ↔ X^(n+m) ∣ F x y z := by
  let r := a+b-m
  have hr : r+m=a+b := by omega
  obtain ⟨A,hA⟩ := (scale oy x).mpr (ox.dvd.mpr (by omega))
  obtain ⟨B,hB⟩ := (scale oz x).mpr (ox.dvd.mpr (by omega))
  let Δ := half y z-A*B
  have hf : F x y z= -(y*z*Δ) := by
    unfold F Δ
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
  have eq := matrix_test (y:=cut n y) (z:=cut n z) (t:=cut n (X^r)) (x:=cut n x) (h:=cut n (half y z)) (A:=cut n A) (B:=cut n B)
    (by rw [←map_mul,hA]) (by rw [←map_mul,hB])
    (by rw [←map_mul,←map_sub,←map_mul,null_iff]; exact u)
    (by rw [←map_mul,←map_sub,←map_mul,null_iff]; exact v)
    (by rw [←map_mul];exact map_dvd _ ty) (by rw [←map_mul];exact map_dvd _ tz)
    (through oy oz (by omega) (r:=r) (by omega))
  change Test n r x y z ↔ _
  rw [Test,eq,←map_mul,←map_sub,←map_mul,null_iff]
  have c := cancel (oy.mul oz) Δ (n-r)
  have d := cancel (DJet.Val.power (k:=k) r) Δ (n-r)
  rw [show a+b+(n-r)=n+m by omega] at c
  rw [show r+(n-r)=n by omega] at d
  exact d.trans c.symm

end
end DFour.Orders

namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

def Reaches (n j : ℕ) (x y z : k⟦X⟧) :=
  ∃ xx yy zz : k⟦X⟧, X^n ∣ xx-x ∧ X^n ∣ yy-y ∧ X^n ∣ zz-z ∧ X^j ∣ F xx yy zz
def Lifts (n : ℕ) (x y z : k⟦X⟧) :=
  ∃ xx yy zz : k⟦X⟧, X^n ∣ xx-x ∧ X^n ∣ yy-y ∧ X^n ∣ zz-z ∧ F xx yy zz=0

theorem changeF {s : ℕ} {xx yy zz : k⟦X⟧}
    (hx : X^l ∣ x) (hy : X^s ∣ y) (hz : X^s ∣ z)
    (sn : s ≤ n) (ln : l ≤ n) (ls : l ≤ s+s)
    (dx : X^n ∣ xx-x) (dy : X^n ∣ yy-y) (dz : X^n ∣ zz-z) :
    X^(n+l) ∣ F xx yy zz-F x y z := by
  have hu : X^l ∣ xx := by simpa using dvd_add (dvd_trans (pow_dvd_pow _ ln) dx) hx
  have hv : X^s ∣ yy := by simpa using dvd_add (dvd_trans (pow_dvd_pow _ sn) dy) hy
  have hw : X^s ∣ zz := by simpa using dvd_add (dvd_trans (pow_dvd_pow _ sn) dz) hz
  have hh : X^s ∣ half yy zz := dvd_mul_of_dvd_right (dvd_add hv hw) _
  have dh : X^n ∣ half yy zz-half y z := by
    unfold half
    rw [←mul_sub,add_sub_add_comm]
    exact dvd_mul_of_dvd_right (dvd_add dy dz) _
  have mul {u v : k⟦X⟧} (du : X^s ∣ u) (dv : X^s ∣ v) : X^l ∣ u*v :=
    dvd_trans (pow_dvd_pow _ ls) (by rw [pow_add]; exact mul_dvd_mul du dv)
  rw [show F xx yy zz-F x y z=(xx-x)*(xx+x)-
    (((yy-y)*(zz*half yy zz)+(zz-z)*(y*half yy zz))+(half yy zz-half y z)*(y*z)) by unfold F;ring,
    pow_add]
  exact dvd_sub (mul_dvd_mul dx (dvd_add hu hx))
    (dvd_add (dvd_add (mul_dvd_mul dy (mul hw hh)) (mul_dvd_mul dz (mul hy hh)))
      (mul_dvd_mul dh (mul hy hz)))

theorem visible [NeZero (2:k)] (ox : DJet.Val x l) (oy : DJet.Val y a) (oz : DJet.Val z b)
    (hn : l<n) (hm : max a b ≤ l) (hs : l≤min a b+min a b)
    (start : X^(n+max a b) ∣ F x y z) :
    (Lifts n x y z ↔ Test n (a+b-l) x y z) ∧
    ∀ m, max a b ≤ m → m ≤ l → (Reaches n (n+m) x y z ↔ Test n (a+b-m) x y z) := by
  have f (m : ℕ) (hi : max a b ≤ m) (lo : m ≤ l) :
      Reaches n (n+m) x y z ↔ Test n (a+b-m) x y z := by
    rw [level ox oy oz hn hi lo (by omega) start]
    constructor
    · rintro ⟨xx,yy,zz,hx,hy,hz,h⟩
      have d := changeF (ox.dvd.mpr le_rfl) (oy.dvd.mpr (min_le_left a b))
        (oz.dvd.mpr (min_le_right a b)) (by omega) hn.le hs hx hy hz
      simpa using dvd_sub h (dvd_trans (pow_dvd_pow _ (show n+m≤n+l by omega)) d)
    exact fun h => ⟨x,y,z,by simp,by simp,by simp,h⟩
  refine ⟨?_,f⟩
  constructor
  · rintro ⟨xx,yy,zz,hx,hy,hz,h⟩
    exact (f l hm le_rfl).mp ⟨xx,yy,zz,hx,hy,hz,by rw [h]; exact dvd_zero _⟩
  intro ht
  have d := (level ox oy oz hn hm le_rfl (by omega) start).mp ht
  obtain ⟨u,hu,hx⟩ := ox
  obtain ⟨xx,dx,eq⟩ := DJet.correct (g:=-(y*z*half y z)) hn u hu hx (by rw [←sub_eq_add_neg];exact d)
  exact ⟨xx,y,z,dx,by simp,by simp,by rw [F,sub_eq_add_neg];exact eq⟩

end
end DFour.Orders

namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

def Short (x f g t : R) := ∀ z : H x f g, t • z=0

theorem short_iff (x f g t : R) :
    Short x f g t ↔ ∀ v, d x f g v=0 → ∃ w, e x f g w=t • v := by
  constructor
  · intro ht v hv
    let z : Cy x f g := ⟨v,hv⟩
    have hz := ht ((Bd x f g).mkQ z)
    rw [←map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  intro ht z
  obtain ⟨v,rfl⟩ := (Bd x f g).mkQ_surjective z
  rw [←map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ht v.val v.property

theorem short_repair {x f g t A : R} (hx : x=f*A)
    (first : ∀ v, f*v=0 → g-f*A^2 ∣ t*v)
    (second : ∀ v, (g-f*A^2)*v=0 → f ∣ t*v) :
    Short x f g t := by
  rw [short_iff]
  intro v hv
  have h : x*v.1+ -g*v.2=0 := congrArg Prod.fst hv
  have i : -f*v.1+x*v.2=0 := congrArg Prod.snd hv
  obtain ⟨w,hw⟩ := first (v.1-A*v.2) (by linear_combination -i + v.2*hx)
  obtain ⟨u,hu⟩ := second v.2 (by linear_combination -h - A*i + (v.1+A*v.2)*hx)
  refine ⟨(u-A*w,w),?_⟩
  apply Prod.ext
  · change x*(u-A*w)+g*w=t*v.1
    linear_combination (u-A*w)*hx - hw - A*hu
  · change f*(u-A*w)+x*w=t*v.2
    linear_combination w*hx - hu

theorem long_test {x f g t A v : R} (hx : x=f*A)
    (hv : (g-f*A^2)*v=0) (bad : ¬ f ∣ t*v) :
    ¬ Short x f g t := by
  rw [short_iff]
  intro ht
  have cyc : d x f g (A*v,v)=0 := by
    apply Prod.ext
    · change x*(A*v)+ -g*v=0
      linear_combination A*v*hx - hv
    · change -f*(A*v)+x*v=0
      linear_combination v*hx
  obtain ⟨w,hw⟩ := ht _ cyc
  apply bad
  have e : f*w.1+x*w.2=t*v := congrArg Prod.snd hw
  exact ⟨w.1+A*w.2,by rw [←e,hx];ring⟩

theorem mod_div (p : DJet.Val y a) (ha : a≤n) :
    cut n y ∣ cut n x ↔ X^a ∣ x := by
  refine ⟨?_,fun h => map_dvd _ ((scale p _).mpr h)⟩
  rintro ⟨w,hw⟩
  obtain ⟨v,rfl⟩ := (show Function.Surjective (cut (k:=k) n) from Ideal.Quotient.mk_surjective) w
  rw [←map_mul,←sub_eq_zero,←map_sub,null_iff] at hw
  simpa using dvd_add (dvd_trans (pow_dvd_pow _ ha) hw) (dvd_mul_of_dvd_left (p.dvd.mpr le_rfl) v)

end
end DFour.Orders

namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

def Width (n m : ℕ) (x f g : k⟦X⟧) :=
  ¬ Short (cut n x) (cut n f) (cut n g) (cut n (X^(m-1)))

theorem endpoint (oy : DJet.Val y a) (yx : y∣x) (an : a≤n) (pos : 0<m) (le : m≤a) :
    Width n m x y g ↔ X^(n+m) ∣ x^2-y*g := by
  obtain ⟨A,hx⟩ := yx
  let Δ := g-y*A^2
  have hf : x^2-y*g= -(y*Δ) := by rw [hx];unfold Δ;ring
  have cx : cut n x=cut n y*cut n A := by rw [←map_mul,hx]
  have cd : cut n Δ = cut n g-cut n y*cut n A^2 := by unfold Δ; rw [map_sub,map_mul,map_pow]
  rw [hf,dvd_neg,show n+m=a+(n+m-a) by omega,cancel oy]
  constructor
  · intro long
    by_contra bad
    obtain ⟨b,lb,ob⟩ := DJet.truncated bad
    apply long
    apply short_repair cx
    · rw [←cd]
      exact through oy ob an (by omega)
    · rw [←cd]
      exact through ob oy (by omega) (by omega)
  intro good
  apply long_test (v:=cut n (X^(a-m))) cx
  · rw [←cd,←map_mul,null_iff,show n=n+m-a+(a-m) by omega,pow_add]
    exact mul_dvd_mul good (dvd_refl _)
  · rw [←map_mul,mod_div oy an,←pow_add,(DJet.Val.power _).dvd]
    omega

def Start (n a b : ℕ) (x y z : k⟦X⟧) :=
  if b≤a then Width n a x y (z*half y z) else Width n b x z (y*half y z)

theorem start_iff (ox : DJet.Val x l) (oy : DJet.Val y a) (oz : DJet.Val z b)
    (hn : l<n) (hm : max a b ≤ l) (pos : 0<max a b) :
    Start n a b x y z ↔ X^(n+max a b) ∣ F x y z := by
  unfold Start
  split
  · rw [endpoint oy ((scale oy x).mpr (ox.dvd.mpr (by omega))) (by omega) (by omega) le_rfl,
       F,max_eq_left (by omega : b≤a),mul_assoc]
  · rw [endpoint oz ((scale oz x).mpr (ox.dvd.mpr (by omega))) (by omega) (by omega) le_rfl,
       F,max_eq_right (by omega : a≤b),mul_comm y z,mul_assoc]

end
end DFour.Orders

namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

def Pass (n a b m : ℕ) (x y z : k⟦X⟧) :=
  if m≤max a b then
    if b≤a then Width n m x y (z*half y z) else Width n m x z (y*half y z)
  else Start n a b x y z ∧ Test n (a+b-m) x y z

theorem pass_iff (ox : DJet.Val x l) (oy : DJet.Val y a) (oz : DJet.Val z b)
    (hn : l<n) (hm : max a b ≤ l) (pos : 0<max a b) (hs : l≤min a b+min a b)
    (lo : 0<m) (hi : m≤l) :
    Pass n a b m x y z ↔ X^(n+m) ∣ F x y z := by
  unfold Pass
  split
  · split
    · rw [endpoint oy ((scale oy x).mpr (ox.dvd.mpr (by omega))) (by omega) lo (by omega),
        F,mul_assoc]
    · rw [endpoint oz ((scale oz x).mpr (ox.dvd.mpr (by omega))) (by omega) lo (by omega),
        F,mul_comm y z,mul_assoc]
  rw [start_iff ox oy oz hn hm pos]
  refine ⟨fun ⟨h,t⟩ => (level ox oy oz hn (by omega) hi (by omega) h).mp t,fun d => ?_⟩
  have h := dvd_trans (pow_dvd_pow _ (by omega : n+max a b≤n+m)) d
  exact ⟨h,(level ox oy oz hn (by omega) hi (by omega) h).mpr d⟩

/-- All finite stages and arcs. No residual congruence is assumed. -/
theorem detection [NeZero (2:k)] (ox : DJet.Val x l) (oy : DJet.Val y a) (oz : DJet.Val z b)
    (hn : l<n) (hm : max a b ≤ l) (pos : 0<max a b) (hs : l≤min a b+min a b) :
    (Lifts n x y z ↔ Pass n a b l x y z) ∧
    ∀ j, 0<j → (Reaches n (n+j) x y z ↔ Pass n a b (min j l) x y z) := by
  have f (j : ℕ) (hj : 0<j) (hi : j≤l) :
      Reaches n (n+j) x y z ↔ Pass n a b j x y z := by
    rw [pass_iff ox oy oz hn hm pos hs hj hi]
    constructor
    · rintro ⟨xx,yy,zz,hx,hy,hz,h⟩
      have d := changeF (ox.dvd.mpr le_rfl) (oy.dvd.mpr (min_le_left a b))
        (oz.dvd.mpr (min_le_right a b)) (by omega) hn.le hs hx hy hz
      simpa using dvd_sub h (dvd_trans (pow_dvd_pow _ (show n+j≤n+l by omega)) d)
    exact fun h => ⟨x,y,z,by simp,by simp,by simp,h⟩
  have allj (j : ℕ) : Lifts n x y z → Reaches n (n+j) x y z := by
    rintro ⟨xx,yy,zz,hx,hy,hz,h⟩
    exact ⟨xx,yy,zz,hx,hy,hz,by rw [h];exact dvd_zero _⟩
  have last := f l (by omega) le_rfl
  have arc : Pass n a b l x y z → Lifts n x y z := by
    intro ht
    have d := (pass_iff ox oy oz hn hm pos hs (by omega) le_rfl).mp ht
    obtain ⟨u,hu,hx⟩ := ox
    obtain ⟨xx,dx,eq⟩ := DJet.correct (g:=-(y*z*half y z)) hn u hu hx (by rw [←sub_eq_add_neg];exact d)
    exact ⟨xx,y,z,dx,by simp,by simp,by rw [F,sub_eq_add_neg];exact eq⟩
  refine ⟨⟨last.mp ∘ allj l,arc⟩,?_⟩
  intro j hj
  rcases le_total j l with h|h
  · rw [min_eq_left h];exact f j hj h
  rw [min_eq_right h]
  refine ⟨?_,allj j ∘ arc⟩
  rintro ⟨xx,yy,zz,hx,hy,hz,d⟩
  exact last.mp ⟨xx,yy,zz,hx,hy,hz,dvd_trans (pow_dvd_pow _ (by omega)) d⟩

end
end DFour.Orders

namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

def Agree (f g f' g' : R) :=
  (∀ v, d 0 f g v=0 ↔ d 0 f' g' v=0) ∧
  (∀ v, (∃ w, e 0 f g w=v) ↔ (∃ w, e 0 f' g' w=v))

theorem same_span {f f' g g' : R} (g0 : g=0) (g1 : g'=0)
    (h : f ∣ f') (i : f' ∣ f) : Agree f g f' g' := by
  subst g; subst g'
  have p (a b : R) (j : a ∣ b) (v : V R) (c : d 0 a 0 v=0) : d 0 b 0 v=0 := by
    obtain ⟨u,rfl⟩ := j
    have cc : -a*v.1+0*v.2=0 := congrArg Prod.snd c
    apply Prod.ext
    · change (0:R)*v.1+ -0*v.2=0
      ring
    · change -(a*u)*v.1+0*v.2=0
      linear_combination u*cc
  have q (a b : R) (j : a ∣ b) (v : V R) (c : ∃ w, e 0 b 0 w=v) : ∃ w, e 0 a 0 w=v := by
    obtain ⟨u,rfl⟩ := j
    obtain ⟨w,rfl⟩ := c
    exact ⟨(u*w.1,0),by simp [e,mat,mul_assoc]⟩
  exact ⟨fun v => ⟨p _ _ h v,p _ _ i v⟩, fun v => ⟨q _ _ i v,q _ _ h v⟩⟩

variable {f f' g₀ g' : R}
def ident (h : Agree f g₀ f' g') : H 0 f g₀ →ₗ[R] H 0 f' g' :=
  Submodule.mapQ _ _ ((Cy 0 f g₀).subtype.codRestrict (Cy 0 f' g')
    (fun v => (h.1 _).mp v.property)) (fun v hv => (h.2 v.val).mp hv)

def identify (h : Agree f g₀ f' g') : H 0 f g₀ ≃ₗ[R] H 0 f' g' :=
  LinearEquiv.ofLinear (ident h) (ident ⟨fun v => (h.1 v).symm,fun v => (h.2 v).symm⟩)
    (by apply LinearMap.ext; intro w; obtain ⟨v,rfl⟩ := (Bd 0 f' g').mkQ_surjective w; rfl)
    (by apply LinearMap.ext; intro w; obtain ⟨v,rfl⟩ := (Bd 0 f g₀).mkQ_surjective w; rfl)

def Twins (u v h u' v' h' : R) :=
  ∃ (S : H 0 u (v*h) ≃ₗ[R] H 0 u' (v'*h')) (T : H 0 v (u*h) ≃ₗ[R] H 0 v' (u'*h')),
    (∀ w, T (onH 0 u v h w)=onH 0 u' v' h' (S w)) ∧
    (∀ w, S (onH 0 v u h w)=onH 0 v' u' h' (T w))

theorem twins {u v h u' v' h' : R} (hh : h=h')
    (s : Agree u (v*h) u' (v'*h')) (t : Agree v (u*h) v' (u'*h')) :
    Twins u v h u' v' h' := by
  subst h'
  refine ⟨identify s,identify t,?_,?_⟩
  · intro w; obtain ⟨a,rfl⟩ := (Bd 0 u (v*h)).mkQ_surjective w; rfl
  · intro w; obtain ⟨a,rfl⟩ := (Bd 0 v (u*h)).mkQ_surjective w; rfl

end
end DFour.Orders

namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

variable [NeZero (2:k)]
def right (c : k) := X^4 * C k (2*c)
def left (c : k) := X^3 * (1-X*C k (2*c))

omit [NeZero (2:k)] in
theorem fixed (c : k) : half (left c) (right c) = X^3*C k ((2:k)⁻¹) := by
  unfold half left right;ring

theorem orders {c : k} (p : c ≠ 0) :
    DJet.Val (left c) 3 ∧ DJet.Val (right c) 4 ∧ DJet.Val (half (left c) (right c)) 3 := by
  rw [fixed]
  exact ⟨⟨1-X*C k (2*c),by rw [isUnit_iff_constantCoeff]; simp,rfl⟩,
    ⟨C k (2*c),by rw [isUnit_iff_constantCoeff]; simp [p,NeZero.ne (2:k)],rfl⟩,
    ⟨C k ((2:k)⁻¹),by rw [isUnit_iff_constantCoeff]; simp [NeZero.ne (2:k)],rfl⟩⟩

theorem together {c d : k} (p : c≠0) (q : d≠0) :
    Twins (cut 5 (left c)) (cut 5 (right c)) (cut 5 (half (left c) (right c)))
      (cut 5 (left d)) (cut 5 (right d)) (cut 5 (half (left d) (right d))) := by
  obtain ⟨i,j,k₁⟩ := orders p
  obtain ⟨i',j',k₂⟩ := orders q
  apply twins (by rw [fixed,fixed])
  · exact same_span (by rw [←map_mul,null_iff];exact (j.mul k₁).dvd.mpr (by decide))
      (by rw [←map_mul,null_iff];exact (j'.mul k₂).dvd.mpr (by decide))
      (map_dvd _ ((scale i _).mpr (i'.dvd.mpr le_rfl)))
      (map_dvd _ ((scale i' _).mpr (i.dvd.mpr le_rfl)))
  · exact same_span (by rw [←map_mul,null_iff];exact (i.mul k₁).dvd.mpr (by decide))
      (by rw [←map_mul,null_iff];exact (i'.mul k₂).dvd.mpr (by decide))
      (map_dvd _ ((scale j _).mpr (j'.dvd.mpr le_rfl)))
      (map_dvd _ ((scale j' _).mpr (j.dvd.mpr le_rfl)))

theorem inv2 : C k (2:k) * C k ((2:k)⁻¹) = 1 := by
  rw [←map_mul,mul_inv_cancel₀ (NeZero.ne _),map_one]

end
end DFour.Orders

namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

variable [NeZero (2:k)]

theorem residue {c : k} (h : Reaches 5 11 0 (left c) (right c)) : ∃ r : k,r^2=c := by
  obtain ⟨xx,yy,zz,dx,dy,dz,E⟩ := h
  rw [sub_zero] at dx
  obtain ⟨u,rfl⟩ := dx
  obtain ⟨v,hv⟩ := dy
  obtain ⟨w,hw⟩ := dz
  rw [sub_eq_iff_eq_add.mp hv,sub_eq_iff_eq_add.mp hw] at E
  let V := X^2*v+(1-X*C k (2*c))
  let W := X*w+C k (2*c)
  have hf : F (X^5*u) (X^5*v+left c) (X^5*w+right c)=
      X^10*(u^2-V*W*(C k ((2:k)⁻¹)*(V+X*W))) := by
    unfold F half left right V W;ring
  rw [hf] at E
  have D := (cancel (DJet.Val.power (k:=k) 10) _ 1).mp E
  rw [pow_one] at D
  obtain ⟨b,hb⟩ := D
  have H := congrArg (constantCoeff k) hb
  simp [V,W] at H
  refine ⟨constantCoeff k u,?_⟩
  have I := mul_inv_cancel₀ (NeZero.ne (2:k))
  linear_combination H + c*I

theorem product (c : k) :
    left c * right c * half (left c) (right c) =
      X^10*(C k c*(1-X*C k (2*c))) := by
  rw [fixed]
  unfold left right
  rw [map_mul]
  linear_combination X^10*C k c*(1-X*(C k 2*C k c))*(inv2 (k:=k))

theorem extend {c : k} (p : c≠0) (q : ∃ r : k,r^2=c) : Lifts 5 0 (left c) (right c) := by
  obtain ⟨r,hr⟩ := q
  obtain ⟨u,_,hu⟩ := DJet.root_series (C k c*(1-X*C k (2*c))) (r:=r)
    (by intro h;apply p;rw [←hr,h];simp) (by simpa using hr)
  refine ⟨X^5*u,left c,right c,by simp,by simp,by simp,?_⟩
  rw [F,product,mul_pow,hu,←pow_mul,sub_self]

theorem sharp {c : k} (p : c≠0) :
    Reaches 5 10 0 (left c) (right c) ∧
    (Reaches 5 11 0 (left c) (right c) ↔ ∃ r : k,r^2=c) ∧
    (Lifts 5 0 (left c) (right c) ↔ ∃ r : k,r^2=c) := by
  have back : Lifts 5 0 (left c) (right c) → Reaches 5 11 0 (left c) (right c) := by
    rintro ⟨xx,yy,zz,a,b,d,e⟩
    exact ⟨xx,yy,zz,a,b,d,by rw [e];exact dvd_zero _⟩
  refine ⟨⟨0,left c,right c,by simp,by simp,by simp,?_⟩,
    ⟨residue,back ∘ extend p⟩,⟨residue ∘ back,extend p⟩⟩
  rw [F,product,zero_pow (by decide : 2≠0),zero_sub,dvd_neg]
  exact dvd_mul_right _ _

theorem foil :
    Lifts 5 0 (left (1:ℚ)) (right 1) ∧
    Reaches 5 10 0 (left (-1:ℚ)) (right (-1)) ∧
    ¬ Reaches 5 11 0 (left (-1:ℚ)) (right (-1)) := by
  refine ⟨extend one_ne_zero ⟨1,by simp⟩,(sharp (neg_ne_zero.mpr one_ne_zero)).1,?_⟩
  intro h
  obtain ⟨r,hr⟩ := residue h
  exact (not_lt_of_ge (sq_nonneg r)) (by rw [hr];norm_num)

end
end DFour.Orders

namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

variable [NeZero (2:k)]

theorem half_low (oy : DJet.Val y a) (oz : DJet.Val z b) (ab : a<b) :
    DJet.Val (half y z) a := by
  have d := oy.close ab (g:=y+z) (by simpa using oz.dvd.mpr le_rfl)
  have u : DJet.Val (C k ((2:k)⁻¹)) 0 :=
    ⟨C k ((2:k)⁻¹),by rw [isUnit_iff_constantCoeff];simp [NeZero.ne (2:k)],by simp⟩
  simpa [half] using u.mul d

theorem minimal (oy : DJet.Val y a) (oz : DJet.Val z b) (ab : a ≠ b)
    (vis : max a b < n) (lifts : Lifts n 0 y z) : 5≤n := by
  obtain ⟨xx,yy,zz,hx,hy,hz,h⟩ := lifts
  rw [sub_zero] at hx
  have py := oy.close (by omega : a<n) hy
  have pz := oz.close (by omega : b<n) hz
  have ph : DJet.Val (half yy zz) (min a b) := by
    rcases lt_or_gt_of_ne ab with hl|hl
    · rw [min_eq_left hl.le];exact half_low py pz hl
    · rw [min_eq_right hl.le,show half yy zz=half zz yy by rw [half,half,add_comm]]
      exact half_low pz py hl
  rw [F,sub_eq_add_neg] at h
  obtain ⟨s,e,p⟩ := DJet.square_order ((py.mul pz).mul ph).neg h
  have := p.dvd.mp hx
  omega

end
end DFour.Orders

namespace DFour.Orders
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable {a b l n r m : ℕ} {x y z g : k⟦X⟧}

variable [NeZero (2:k)]
theorem uneven_control {c : k} (hc : c≠0) (d : ℕ) (h : 3≤d) (u : d≤4)
    (py : DJet.Val y 3) (pz : DJet.Val z d)
    (mul : y*z*half y z=X^10*(1+2*X)) :
    let w := X^5*C k c
    (Lifts 6 w y z ↔ Test 6 (3+d-5) w y z) ∧
    (Test 6 (3+d-5) w y z ↔ c^2=1) ∧ Reaches 6 10 w y z := by
  intro w
  have px : DJet.Val w 5 := ⟨C k c,by rw [isUnit_iff_constantCoeff];simp [hc],rfl⟩
  have res : F w y z=X^10*(C k (c^2)-(1+2*X)) := by
    rw [F,mul,map_pow];unfold w;ring
  have ok : X^(6+max 3 d) ∣ F w y z := by
    rw [res];exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  refine ⟨(visible px py pz (by decide) (by omega) (by omega) ok).1,?_,
    ⟨w,y,z,by simp,by simp,by simp,by rw [res];exact dvd_mul_right _ _⟩⟩
  rw [level px py pz (by decide) (by omega) le_rfl (by omega) ok,res]
  rw [show 6+5=10+1 by decide,cancel (DJet.Val.power 10),pow_one]
  constructor
  · rintro ⟨r,hr⟩
    have e := congrArg (constantCoeff k) hr
    simpa [sub_eq_zero] using e
  · intro e
    rw [e,map_one]
    exact ⟨-2,by ring⟩

theorem unequal {c : k} (hc : c≠0) :
    let w := X^5*C k c
    (Lifts 6 w (X^3) (2*X^4) ↔ Test 6 2 w (X^3) (2*X^4)) ∧
    (Test 6 2 w (X^3) (2*X^4) ↔ c^2=1) ∧ Reaches 6 10 w (X^3) (2*X^4) := by
  apply uneven_control hc 4 (by decide) (by decide) (DJet.Val.power 3)
  · exact ⟨2,by rw [isUnit_iff_constantCoeff,map_ofNat,isUnit_iff_ne_zero];exact NeZero.ne _,mul_comm _ _⟩
  have i := inv2 (k:=k)
  rw [map_ofNat] at i
  unfold half
  linear_combination X^10*(1+2*X)*i

theorem cancellation {c : k} (hc : c≠0) :
    let w := X^5*C k c
    let v : k⟦X⟧ := -X^3-2*X^4
    half (X^3) v = -X^4 ∧ (Lifts 6 w (X^3) v ↔ Test 6 1 w (X^3) v) ∧
    (Test 6 1 w (X^3) v ↔ c^2=1) ∧ Reaches 6 10 w (X^3) v := by
  intro w v
  have hh : half (X^3) v = -X^4 := by
    have i := inv2 (k:=k)
    rw [map_ofNat] at i
    unfold half v
    linear_combination -X^4*i
  refine ⟨hh,uneven_control hc 3 (by decide) (by decide) (DJet.Val.power 3) ?_ ?_⟩
  · exact ⟨-1-2*X,by rw [isUnit_iff_constantCoeff];simp,by unfold v;ring⟩
  · rw [hh];unfold v;ring

end
end DFour.Orders

#print axioms DFour.Orders.matrix_test
#print axioms DFour.Orders.null_iff
#print axioms DFour.Orders.cancel
#print axioms DFour.Orders.scale
#print axioms DFour.Orders.through
#print axioms DFour.Orders.level
#print axioms DFour.Orders.changeF
#print axioms DFour.Orders.visible
#print axioms DFour.Orders.short_iff
#print axioms DFour.Orders.short_repair
#print axioms DFour.Orders.long_test
#print axioms DFour.Orders.mod_div
#print axioms DFour.Orders.endpoint
#print axioms DFour.Orders.start_iff
#print axioms DFour.Orders.pass_iff
#print axioms DFour.Orders.detection
#print axioms DFour.Orders.same_span
#print axioms DFour.Orders.twins
#print axioms DFour.Orders.fixed
#print axioms DFour.Orders.orders
#print axioms DFour.Orders.together
#print axioms DFour.Orders.inv2
#print axioms DFour.Orders.residue
#print axioms DFour.Orders.product
#print axioms DFour.Orders.extend
#print axioms DFour.Orders.sharp
#print axioms DFour.Orders.foil
#print axioms DFour.Orders.half_low
#print axioms DFour.Orders.minimal
#print axioms DFour.Orders.uneven_control
#print axioms DFour.Orders.unequal
#print axioms DFour.Orders.cancellation
