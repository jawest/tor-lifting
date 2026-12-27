import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Split D4 and a balanced family of jets. The test uses the explicit
first homology quotient of the specialized 2-periodic free resolutions.
No comparison to the bundled Mathlib derived functor is assumed. -/
namespace DFour
noncomputable section
variable {R : Type*} [CommRing R] {k : Type*} [Field k]

abbrev V (R : Type*) := R × R
def mat (a b c d : R) : V R →ₗ[R] V R where
  toFun v := (a*v.1 + b*v.2,c*v.1 + d*v.2)
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, mul_add]; congr 1 <;> ring
  map_smul' k v := by
    change (a*(k*v.1) + b*(k*v.2),c*(k*v.1) + d*(k*v.2)) = (k*_,k*_)
    congr 1 <;> ring

def d (x f g : R) := mat x (-g) (-f) x
def e (x f g : R) := mat x g f x
def cross (h : R) := mat 0 h 1 0
def gen (x f : R) (v : V R) := f*v.1+x*v.2

theorem factor (x f g : R) (v : V R) :
    d x f g (e x f g v)=(x^2-f*g) • v ∧
    e x f g (d x f g v)=(x^2-f*g) • v := by
  constructor <;> apply Prod.ext <;> simp [d,e,mat] <;> ring

theorem chain (x a b h : R) (v : V R) :
    cross h (d x a (b*h) v)=d x b (a*h) (cross h v) ∧
    cross h (e x a (b*h) v)=e x b (a*h) (cross h v) ∧
    cross h (cross h v)=h • v := by
  refine ⟨?_,?_,?_⟩ <;> apply Prod.ext <;> simp [d,e,cross,mat] <;> ring

theorem onGenerators (x a b h : R) (eq : x^2=a*(b*h)) (v : V R) :
    a*gen x b (cross h v)=x*gen x a v := by
  simp [gen,cross,mat]
  linear_combination -v.2*eq

/-- Free resolution of the image of [f,x]. -/
def Resolves (x f g : R) : Prop :=
  (∀ v, gen x f v=0 ↔ ∃ w, d x f g w=v) ∧
  (∀ v, d x f g v=0 ↔ ∃ w, e x f g w=v) ∧
  (∀ v, e x f g v=0 ↔ ∃ w, d x f g w=v)

open Polynomial in
theorem resolve {A : Type*} [CommRing A] [IsDomain A] (π : A[X] →+* R)
    (onto : Function.Surjective π) (a g : A) (ha : a≠0)
    (ker : ∀ p, π p=0 ↔ X^2-C a*C g ∣ p) :
    Resolves (π X) (π (C a)) (π (C g)) := by
  let x := π X
  let f := π (C a)
  let b := π (C g)
  have eq : x^2-f*b=0 := by unfold x f b;rw [←map_mul,←map_pow,←map_sub,ker]
  have rel : ∀ v, gen x f v=0 ↔ ∃ w, d x f b w=v := by
    rintro ⟨r,s⟩
    constructor
    · intro p
      obtain ⟨U,rfl⟩ := onto r
      obtain ⟨V,rfl⟩ := onto s
      change π (C a)*π U + π X*π V=0 at p
      rw [←map_mul,←map_mul,←map_add,ker] at p
      obtain ⟨H,h⟩ := p
      have j : C a*(U+C g*H)=X*(X*H-V) := by linear_combination h
      have k : X ∣ U+C g*H := by
        have m : X ∣ C a*(U+C g*H) := ⟨_,j⟩
        rw [X_dvd_iff,coeff_C_mul] at m
        exact X_dvd_iff.mpr ((mul_eq_zero.mp m).resolve_left ha)
      obtain ⟨L,l⟩ := k
      have u : X*L + -(C g)*H=U := by linear_combination -l
      have v : -(C a)*L+X*H=V := by
        apply mul_left_cancel₀ (X_ne_zero (R:=A))
        linear_combination -j + C a*l
      refine ⟨(π L,π H),?_⟩
      apply Prod.ext
      · simpa [d,mat,x,f,b] using congrArg π u
      · simpa [d,mat,x,f,b] using congrArg π v
    rintro ⟨w,h⟩
    rw [←h]
    change f*(x*w.1 + -b*w.2)+x*(-f*w.1+x*w.2)=0
    linear_combination w.2*eq
  have both (v : V R) := factor x f b v
  simp only [eq,zero_smul] at both
  refine ⟨rel,fun v => ⟨?_,?_⟩,fun v => ⟨?_,?_⟩⟩
  · intro h
    have p : gen x f (v.1,-v.2)=0 := by
      have m : -f*v.1+x*v.2=0 := congrArg Prod.snd h
      unfold gen
      dsimp
      linear_combination -m
    obtain ⟨w,e1⟩ := (rel _).mp p
    have p1 : x*w.1 + -b*w.2=v.1 := congrArg Prod.fst e1
    have p2 : -f*w.1+x*w.2= -v.2 := congrArg Prod.snd e1
    refine ⟨(w.1,-w.2),?_⟩
    apply Prod.ext
    · change x*w.1+b*(-w.2)=v.1
      linear_combination p1
    · change f*w.1+x*(-w.2)=v.2
      linear_combination -p2
  · rintro ⟨w,rfl⟩
    exact (both w).1
  · intro h
    exact (rel _).mp (congrArg Prod.snd h)
  · rintro ⟨w,rfl⟩
    exact (both w).2

end
end DFour
namespace DFour
noncomputable section
variable {R : Type*} [CommRing R] {k : Type*} [Field k]

open Polynomial in
theorem surface {A : Type*} [CommRing A] [IsDomain A] (a b h : A)
    (ha : a≠0) (hb : b≠0) :
    let π := Ideal.Quotient.mk (Ideal.span {X^2-C a*C (b*h)} : Ideal A[X])
    Resolves (π X) (π (C a)) (π (C b)*π (C h)) ∧
    Resolves (π X) (π (C b)) (π (C a)*π (C h)) := by
  intro π
  have ker : ∀ u, π u=0 ↔ X^2-C a*C (b*h) ∣ u :=
    fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  rw [show π (C b)*π (C h) = π (C (b*h)) from (map_mul (π.comp C) b h).symm,
      show π (C a)*π (C h) = π (C (a*h)) from (map_mul (π.comp C) a h).symm]
  refine ⟨resolve π Ideal.Quotient.mk_surjective a (b*h) ha ker,
    resolve π Ideal.Quotient.mk_surjective b (a*h) hb ?_⟩
  intro u
  rw [ker,map_mul,map_mul,mul_left_comm]

abbrev Cy (x f g : R) := LinearMap.ker (d x f g)
abbrev Bd (x f g : R) := (LinearMap.range (e x f g)).comap (Cy x f g).subtype
abbrev H (x f g : R) := (Cy x f g) ⧸ (Bd x f g)

def onCy (x a b h : R) : Cy x a (b*h) →ₗ[R] Cy x b (a*h) :=
  ((cross h).comp (Cy x a (b*h)).subtype).codRestrict _ (by
    intro v
    change d x b (a*h) (cross h v.val)=0
    rw [←(chain x a b h _).1,show d x a (b*h) v.val=0 from v.property,map_zero])

def onH (x a b h : R) : H x a (b*h) →ₗ[R] H x b (a*h) :=
  Submodule.mapQ _ _ (onCy x a b h) (by
    intro v hv
    change ∃ w, e x a (b*h) w=v.val at hv
    obtain ⟨w,hw⟩ := hv
    change ∃ w, e x b (a*h) w=cross h v.val
    exact ⟨cross h w,by rw [←hw,(chain x a b h _).2.1]⟩)

theorem killed (x a b h t : R) :
    (∀ z, t • onH x a b h z=0) ↔
    ∀ v, d x a (b*h) v=0 → ∃ w, e x b (a*h) w=t • cross h v := by
  constructor
  · intro ht v hv
    let z : Cy x a (b*h) := ⟨v,hv⟩
    have hz := ht ((Bd x a (b*h)).mkQ z)
    change t • (Bd x b (a*h)).mkQ (onCy x a b h z)=0 at hz
    rw [←map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  intro ht z
  obtain ⟨v,rfl⟩ := (Bd x a (b*h)).mkQ_surjective z
  change t • (Bd x b (a*h)).mkQ (onCy x a b h v)=0
  rw [←map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ht v.val v.property

end
end DFour
namespace DFour
noncomputable section
variable {R : Type*} [CommRing R] {k : Type*} [Field k]

def shear (w : R) : V R ≃ₗ[R] V R where
  toFun v := (v.1+w*v.2,v.2)
  invFun v := (v.1-w*v.2,v.2)
  left_inv := by intro v; simp
  right_inv := by intro v; simp
  map_add' := by intro v u; simp; ring
  map_smul' := by intro s v; simp; ring

/-- In each parity the two specialized periodic complexes are isomorphic
to the b=0 complex. The alternating signs are essential. -/
theorem bare (t b : R) (h : t^4=0) (v : V R) :
    d (b*t^3) (t^2) (t^2*t^2) (shear (b*t) v) =
      shear (-(b*t)) (d 0 (t^2) (t^2*t^2) v) ∧
    e (b*t^3) (t^2) (t^2*t^2) (shear (-(b*t)) v) =
      shear (b*t) (e 0 (t^2) (t^2*t^2) v) := by
  constructor <;> apply Prod.ext <;> simp [d,e,mat,shear]
  · linear_combination b^2*v.2*h
  · ring
  · linear_combination -b^2*v.2*h
  · ring

theorem witness (t b : R) (h : t^4=0)
    (q : ∀ z, t • onH (b*t^3) (t^2) (t^2) (t^2) z=0) :
    (1-b^2)*t^3=0 := by
  have cyc : d (b*t^3) (t^2) (t^2*t^2) (b*t,1)=0 := by
    apply Prod.ext <;> simp [d,mat]
    · linear_combination (b^2-1)*h
    · ring
  obtain ⟨w,hw⟩ := (killed _ _ _ _ _).mp q _ cyc
  have e1 : b*t^3*w.1+t^2*t^2*w.2=t*(0*(b*t)+t^2*1) := congrArg Prod.fst hw
  have e2 : t^2*w.1+b*t^3*w.2=t*(1*(b*t)+0*1) := congrArg Prod.snd hw
  linear_combination -e1 + b*t*e2 + (1-b^2)*w.2*h

theorem detect (t b : R) (h : t^4=0) (ann : ∀ x, t^2*x=0 → t^2 ∣ x) :
    (∀ z, t • onH (b*t^3) (t^2) (t^2) (t^2) z=0) ↔ (1-b^2)*t^3=0 := by
  refine ⟨witness t b h,?_⟩
  intro eq
  rw [killed]
  intro v p
  have e2 : -(t^2)*v.1+b*t^3*v.2=0 := congrArg Prod.snd p
  obtain ⟨r,hr⟩ := ann (v.1-b*t*v.2) (by linear_combination -e2)
  refine ⟨(b*v.2+t*r,0),?_⟩
  apply Prod.ext
  · change b*t^3*(b*v.2+t*r)+t^2*t^2*0=t*(0*v.1+t^2*v.2)
    linear_combination -v.2*eq + b*r*h
  · change t^2*(b*v.2+t*r)+b*t^3*0=t*(1*v.1+0*v.2)
    linear_combination -t*hr

end
end DFour
namespace DFour
noncomputable section
variable {R : Type*} [CommRing R] {k : Type*} [Field k]

open PowerSeries
variable {s : ℕ}

def Cut (k : Type*) [Field k] (s : ℕ) : Ideal k⟦X⟧ :=
  Ideal.span {((X:k⟦X⟧)^s)^4}
abbrev Jet (k : Type*) [Field k] (s : ℕ) := k⟦X⟧ ⧸ Cut k s
def red (k : Type*) [Field k] (s : ℕ) : k⟦X⟧ →+* Jet k s :=
  Ideal.Quotient.mk _
def tau (k : Type*) [Field k] (s : ℕ) : Jet k s := red k s (X^s)
def sc (s : ℕ) (b : k) : Jet k s := red k s (C k b)

theorem red_zero (u : k⟦X⟧) : red k s u=0 ↔ (X^s)^4 ∣ u :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem nil (k : Type*) [Field k] (s : ℕ) : tau k s ^ 4=0 := by
  rw [tau,←map_pow,red_zero]

theorem annihilator (x : Jet k s) (h : tau k s ^ 2*x=0) : tau k s ^ 2 ∣ x := by
  obtain ⟨u,rfl⟩ := (show Function.Surjective (red k s) from Ideal.Quotient.mk_surjective) x
  rw [tau,←map_pow,←map_mul,red_zero] at h
  obtain ⟨r,p⟩ := h
  have e : u=(X^s)^2*r := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero s X_ne_zero))
    rw [p]
    ring
  exact ⟨red k s r,by rw [e,map_mul,map_pow];rfl⟩

theorem constant_drop (hs : 0<s) (u : k⟦X⟧) (h : X^s ∣ u) :
    constantCoeff k u=0 := by
  obtain ⟨v,rfl⟩ := h
  rw [map_mul,map_pow,constantCoeff_X,zero_pow hs.ne',zero_mul]

theorem obstruction (hs : 0<s) (b : k) :
    (1-sc s b^2)*tau k s ^ 3=0 ↔ b^2=1 := by
  rw [sc,tau,←map_pow,←map_one (red k s),←map_sub,←map_pow (red k s) (X^s) 3,←map_mul,red_zero]
  constructor
  · rintro ⟨r,eq⟩
    have e : 1-(C k b)^2=X^s*r := by
      apply mul_right_cancel₀ (pow_ne_zero 3 (pow_ne_zero s X_ne_zero))
      rw [eq]
      ring
    have m := constant_drop hs (1-(C k b)^2) ⟨r,e⟩
    rw [map_sub,map_one,map_pow,constantCoeff_C,sub_eq_zero] at m
    exact m.symm
  intro hb
  rw [←map_pow,hb,map_one,sub_self,zero_mul]
  exact dvd_zero _

end
end DFour
namespace DFour
noncomputable section
variable {R : Type*} [CommRing R] {k : Type*} [Field k]

open PowerSeries
variable {s : ℕ}

/-- Split D4 in characteristic different from two. -/
def residual (x y z : k⟦X⟧) := 2*x^2-y*z*(y+z)
def Col (s : ℕ) (b : k) (x y z : k⟦X⟧) :=
  red k s x = sc s b * tau k s ^ 3 ∧ red k s y = tau k s ^ 2 ∧ red k s z = tau k s ^ 2

def FiniteLift (s m : ℕ) (b : k) :=
  ∃ x y z, Col s b x y z ∧ X^m ∣ residual x y z
def Arc (s : ℕ) (b : k) :=
  ∃ x y z, Col s b x y z ∧ residual x y z=0

theorem raw (s : ℕ) (b : k) :
    Col s b (C k b*(X^s)^3) ((X^s)^2) ((X^s)^2) ∧
    residual (C k b*(X^s)^3) ((X^s)^2) ((X^s)^2) =
      X^(6*s)*(2*((C k b)^2-1)) := by
  constructor
  · simp [Col,tau,sc,map_pow]
  unfold residual
  rw [Nat.mul_comm 6, pow_mul]
  ring

theorem lift_test [NeZero (2:k)] (hs : 0<s) {b : k} {m : ℕ}
    (h : FiniteLift s m b) (hm : 6*s<m) : b^2=1 := by
  obtain ⟨x,y,z,⟨hx,hy,hz⟩,eq⟩ := h
  let P : k⟦X⟧ := X^s
  obtain ⟨U,hu⟩ := (red_zero (s:=s) (x-C k b*P^3)).mp
    (by rw [map_sub,map_mul,map_pow,hx];exact sub_self _)
  obtain ⟨V,hv⟩ := (red_zero (s:=s) (y-P^2)).mp
    (by rw [map_sub,map_pow,hy];exact sub_self _)
  obtain ⟨W,hw⟩ := (red_zero (s:=s) (z-P^2)).mp
    (by rw [map_sub,map_pow,hz];exact sub_self _)
  change x-C k b*P^3=P^4*U at hu
  change y-P^2=P^4*V at hv
  change z-P^2=P^4*W at hw
  let A := C k b+P*U
  let B := 1+P^2*V
  let D := 1+P^2*W
  have u : x=P^3*A := by unfold A;linear_combination hu
  have v : y=P^2*B := by unfold B;linear_combination hv
  have w : z=P^2*D := by unfold D;linear_combination hw
  have f : residual x y z=X^(6*s)*(2*A^2-B*D*(B+D)) := by
    rw [u,v,w,residual,Nat.mul_comm 6,pow_mul]
    change 2*(P^3*A)^2-P^2*B*(P^2*D)*(P^2*B+P^2*D)=P^6*_
    ring
  rw [f] at eq
  obtain ⟨r,hr⟩ := dvd_trans (pow_dvd_pow (X:k⟦X⟧) (show 6*s+1≤m by omega)) eq
  have l : 2*A^2-B*D*(B+D)=X*r := by
    apply mul_left_cancel₀ (pow_ne_zero (6*s) X_ne_zero)
    rw [hr,pow_succ,mul_assoc]
  have g := constant_drop (s:=1) (by decide) _ (show X^1 ∣ 2*A^2-B*D*(B+D) from
    ⟨r,by rw [pow_one,l]⟩)
  have cp : constantCoeff k P=0 := constant_drop hs _ (dvd_refl _)
  simp [A,B,D,cp,one_add_one_eq_two] at g
  exact mul_left_cancel₀ (NeZero.ne (2:k)) (by rw [mul_one];exact sub_eq_zero.mp g)

theorem arc_iff [NeZero (2:k)] (hs : 0<s) (b : k) :
    Arc s b ↔ b^2=1 := by
  constructor
  · rintro ⟨x,y,z,p,e⟩
    exact lift_test hs (m:=6*s+1) ⟨x,y,z,p,by rw [e];exact dvd_zero _⟩ (by omega)
  intro h
  obtain ⟨p,e⟩ := raw s b
  exact ⟨_,_,_,p,by rw [e,←map_pow,h,map_one,sub_self,mul_zero,mul_zero]⟩

theorem finite_iff [NeZero (2:k)] (hs : 0<s) (m : ℕ) (b : k) :
    FiniteLift s m b ↔ m≤6*s ∨ b^2=1 := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun p => lift_test hs h (by omega)
  rintro (p|q)
  · obtain ⟨a,e⟩ := raw s b
    exact ⟨_,_,_,a,by rw [e];exact dvd_mul_of_dvd_left (pow_dvd_pow _ p) _⟩
  obtain ⟨x,y,z,p,e⟩ := (arc_iff hs b).mpr q
  exact ⟨x,y,z,p,by rw [e];exact dvd_zero _⟩

end
end DFour
namespace DFour
noncomputable section
variable {R : Type*} [CommRing R] {k : Type*} [Field k]

open PowerSeries
variable {s : ℕ}

def Test (s : ℕ) (b : k) : Prop :=
  let t := tau k s
  ∀ z, t • onH (sc s b*t^3) (t^2) (t^2) (t^2) z=0

theorem arrow_iff (hs : 0<s) (b : k) : Test s b ↔ b^2=1 :=
  (detect _ _ (nil k s) annihilator).trans (obstruction hs b)

theorem balanced [NeZero (2:k)] (hs : 0<s) (b : k) :
    (Test s b ↔ Arc s b) ∧
    (∀ m : ℕ, FiniteLift s m b ↔ m≤6*s ∨ Test s b) :=
  ⟨(arrow_iff hs b).trans (arc_iff hs b).symm,
    fun m => by rw [finite_iff hs,arrow_iff hs]⟩

theorem sign_control :
    (Arc 1 (1:ℚ) ∧ Test 1 (1:ℚ)) ∧ (Arc 1 (-1:ℚ) ∧ Test 1 (-1:ℚ)) ∧
    FiniteLift 1 6 (2:ℚ) ∧ ¬FiniteLift 1 7 (2:ℚ) ∧ ¬Test 1 (2:ℚ) ∧ ¬Arc 1 (2:ℚ) := by
  simp only [finite_iff (by decide : 0<1),arc_iff (by decide : 0<1),arrow_iff (by decide : 0<1)]
  norm_num

section Chart
open Polynomial
abbrev Plane (k : Type*) [Field k] := Polynomial (Polynomial k)
def Y (k : Type*) [Field k] : Plane k := Polynomial.C Polynomial.X
def Z (k : Type*) [Field k] : Plane k := Polynomial.X
def L (k : Type*) [Field k] : Plane k :=
  Polynomial.C (Polynomial.C ((2:k)⁻¹)) * (Y k + Z k)

end Chart

end
end DFour
namespace DFour
noncomputable section
variable {R : Type*} [CommRing R] {k : Type*} [Field k]

/-- The rule [f,x] ↦ [x,bh] on generators respects equality in the ideal. -/
theorem descends {x a b h : R} (p : Resolves x a (b*h)) (q : Resolves x b (a*h))
    (v w : V R) (e : gen x a v=gen x a w) :
    gen x b (cross h v)=gen x b (cross h w) := by
  have z : gen x a (v-w)=0 := by simp [gen] at e ⊢;linear_combination e
  obtain ⟨r,m⟩ := (p.1 _).mp z
  have n := (q.1 _).mpr (show ∃ u, d x b (a*h) u=cross h (v-w) from
    ⟨cross h r,by rw [←m,(chain x a b h _).1]⟩)
  rw [map_sub] at n
  simp [gen] at n ⊢
  linear_combination n

theorem invariant {M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup M'] [AddCommGroup N'] [Module R M] [Module R N]
    [Module R M'] [Module R N'] (f : M →ₗ[R] N) (g : M' →ₗ[R] N')
    (u : M ≃ₗ[R] M') (v : N ≃ₗ[R] N') (sq : ∀ x, v (f x)=g (u x)) (t : R) :
    (∀ x, t • f x=0) ↔ ∀ y, t • g y=0 := by
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := u.surjective y
    rw [←sq,←map_smul,h,map_zero]
  intro h x
  apply v.injective
  rw [map_smul,sq,h,map_zero]

theorem nonzero {t : R} (h : t^4=0) (p : t^3≠0) :
    onH (1*t^3) (t^2) (t^2) (t^2) ≠ 0 := by
  intro m
  have z : ∀ v, (1:R) • onH (1*t^3) (t^2) (t^2) (t^2) v=0 := by simp [m]
  have cyc : d (1*t^3) (t^2) (t^2*t^2) (t,1)=0 := by
    apply Prod.ext <;> simp [d,mat] <;> ring
  obtain ⟨w,hw⟩ := (killed _ _ _ _ _).mp z _ cyc
  rw [one_smul] at hw
  have k : t^2*w.1+1*t^3*w.2=1*t+0*1 := congrArg Prod.snd hw
  apply p
  linear_combination -(t^2)*k+(w.1+t*w.2)*h

theorem nonzero_good (k : Type*) [Field k] (s : ℕ) (hs : 0<s) :
    onH (sc s (1:k)*tau k s^3) (tau k s^2) (tau k s^2) (tau k s^2) ≠ 0 := by
  rw [sc,map_one,map_one]
  apply nonzero (nil k s)
  intro h
  have e := (obstruction hs (0:k)).mp (by rw [h,mul_zero])
  simp at e

end
end DFour
namespace DFour
noncomputable section
variable {R : Type*} [CommRing R] {k : Type*} [Field k]

def push {S : Type*} [CommRing S] (φ : R →+* S) (v : V R) : V S :=
  (φ v.1, φ v.2)

theorem natural {S : Type*} [CommRing S] (φ : R →+* S) (x a b h : R) (v : V R) :
    push φ (d x a (b*h) v) = d (φ x) (φ a) (φ b*φ h) (push φ v) ∧
    push φ (e x a (b*h) v) = e (φ x) (φ a) (φ b*φ h) (push φ v) ∧
    push φ (cross h v) = cross (φ h) (push φ v) ∧
    φ (gen x a v)=gen (φ x) (φ a) (push φ v) := by
  simp [push,d,e,cross,gen,mat]

def Invisible (x a b h t : R) : Prop :=
  ∀ z, t • onH x a b h z=0


open Polynomial in
def Certified {A : Type*} [CommRing A] (a c h : A) (s : ℕ) (b : k) : Prop :=
  let R := A[X] ⧸ (Ideal.span {X^2-C a*C (c*h)} : Ideal A[X])
  let π : A[X] →+* R := Ideal.Quotient.mk _
  let x := π X
  let y := π (C a)
  let z := π (C c)
  let l := π (C h)
  x^2=y*(z*l) ∧ Resolves x y (z*l) ∧ Resolves x z (y*l) ∧
  ∃ φ : R →+* Jet k s, φ x=sc s b*tau k s^3 ∧ φ y=tau k s^2 ∧
      φ z=tau k s^2 ∧ φ l=tau k s^2 ∧
      (Invisible (φ x) (φ y) (φ z) (φ l) (tau k s) ↔ Arc s b) ∧
      (∀ m, FiniteLift s m b ↔ m≤6*s ∨
        Invisible (φ x) (φ y) (φ z) (φ l) (tau k s))

open Polynomial in
theorem actualJet [NeZero (2:k)] {A : Type*} [CommRing A] [IsDomain A]
    {s : ℕ} (hs : 0<s) (b : k) (a c h : A) (ha : a≠0) (hc : c≠0)
    (ρ : A →+* Jet k s) (py : ρ a=tau k s^2)
    (pz : ρ c=tau k s^2) (pl : ρ h=tau k s^2) :
    Certified a c h s b := by
  let t := tau k s
  let rel : A[X] := X^2-C a*C (c*h)
  let I : Ideal A[X] := Ideal.span {rel}
  let π := Ideal.Quotient.mk I
  have p : π rel=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have r : π X^2=π (C a)*(π (C c)*π (C h)) := by
    simp only [rel,map_sub,map_pow,map_mul] at p
    exact sub_eq_zero.mp p
  let F := eval₂RingHom ρ (sc s b*t^3)
  have inK : F rel=0 := by
    have n : t^4=0 := nil k s
    unfold rel
    rw [map_sub,map_pow,map_mul]
    simp only [F,coe_eval₂RingHom,eval₂_X,eval₂_C]
    rw [map_mul,py,pz,pl]
    unfold t at n ⊢
    linear_combination ((sc s b)^2-1)*(tau k s)^2*n
  have onI : ∀ q, q ∈ I → F q=0 := by
    intro q l
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp l
    rw [map_mul,inK,zero_mul]
  let φ := Ideal.Quotient.lift I F onI
  have hx : φ (π X)=sc s b*t^3 := by simp [φ,π,F]
  have hy : φ (π (C a))=t^2 := by simp [φ,π,F,py,t]
  have hz : φ (π (C c))=t^2 := by simp [φ,π,F,pz,t]
  have hl : φ (π (C h))=t^2 := by simp [φ,π,F,pl,t]
  have pair := surface a c h ha hc
  refine ⟨r,pair.1,pair.2,φ,hx,hy,hz,hl,?_⟩
  have m (x y z l : Jet k s) (i : x=sc s b*t^3) (j : y=t^2) (p : z=t^2) (q : l=t^2) :
      (Invisible x y z l t ↔ Arc s b) ∧
      (∀ m, FiniteLift s m b ↔ m≤6*s ∨ Invisible x y z l t) := by
    rw [i,j,p,q]
    exact balanced hs b
  exact m _ _ _ _ hx hy hz hl

open Polynomial in
theorem joined [NeZero (2:k)] {s : ℕ} (hs : 0<s) (b : k) :
    Certified (Y k) (Z k) (L k) s b := by
  let t := tau k s
  let ι := (red k s).comp (PowerSeries.C k)
  let ρ := eval₂RingHom (eval₂RingHom ι (t^2)) (t^2)
  have py : ρ (Y k)=t^2 := by simp [Y,ρ]
  have pz : ρ (Z k)=t^2 := by simp [Z,ρ]
  have pl : ρ (L k)=t^2 := by
    rw [L,map_mul,map_add,py,pz,←two_mul,←mul_assoc]
    have m : ρ (Polynomial.C (Polynomial.C ((2:k)⁻¹)))=ι ((2:k)⁻¹) := by simp [ρ]
    rw [m,←map_ofNat ι 2,←map_mul,inv_mul_cancel₀ (NeZero.ne (2:k)),map_one,one_mul]

  exact actualJet hs b (Y k) (Z k) (L k) (by simp [Y]) (by simp [Z]) ρ py pz pl

end
end DFour

#print axioms DFour.factor
#print axioms DFour.chain
#print axioms DFour.onGenerators
#print axioms DFour.resolve
#print axioms DFour.surface
#print axioms DFour.killed
#print axioms DFour.bare
#print axioms DFour.witness
#print axioms DFour.detect
#print axioms DFour.red_zero
#print axioms DFour.nil
#print axioms DFour.annihilator
#print axioms DFour.constant_drop
#print axioms DFour.obstruction
#print axioms DFour.raw
#print axioms DFour.lift_test
#print axioms DFour.arc_iff
#print axioms DFour.finite_iff
#print axioms DFour.arrow_iff
#print axioms DFour.balanced
#print axioms DFour.sign_control
#print axioms DFour.descends
#print axioms DFour.invariant
#print axioms DFour.nonzero
#print axioms DFour.nonzero_good
#print axioms DFour.natural
#print axioms DFour.actualJet
#print axioms DFour.joined
