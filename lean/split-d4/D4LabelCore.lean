import D4Divided
/-! Labeled pairs on actual first homology. The omitted factor is fully
recoverable even at unequal endpoint lengths. See recover, compressed,
three_pairs and rational_pairs. -/
namespace DFour.Label
noncomputable section
open PowerSeries Orders Profile
variable {k : Type*} [Field k] {N a b d : ℕ} {f g h w : k⟦X⟧}

abbrev Node (N : ℕ) (f : k⟦X⟧) := H 0 (cut N f) 0

def edge (f g h : k⟦X⟧) (p : cut N g*cut N h=0) (q : cut N f*cut N h=0) :
    Node N f →ₗ[ModT k N] Node N g :=
  (ident (same_span q rfl (dvd_refl _) (dvd_refl _))).comp
    ((onH 0 (cut N f) (cut N g) (cut N h)).comp
      (ident (same_span rfl p (dvd_refl _) (dvd_refl _))))

def point (p : DJet.Val f a) (l : a<N) (x y : k⟦X⟧) : Node N f :=
  (Bd 0 (cut N f) 0).mkQ ⟨rep N a x y, (cycles p l _).mpr ⟨x,y,rfl⟩⟩

theorem onto (p : DJet.Val f a) (l : a<N) (z : Node N f) :
    ∃ x y, point p l x y=z := by
  obtain ⟨v,rfl⟩ := (Bd 0 (cut N f) 0).mkQ_surjective z
  obtain ⟨x,y,e⟩ := (cycles p l v.val).mp v.property
  exact ⟨x,y,congrArg (Bd 0 (cut N f) 0).mkQ (Subtype.ext e)⟩

theorem smul_point (p : DJet.Val f a) (l : a<N) (u x y : k⟦X⟧) :
    cut N u • point p l x y=point p l (u*x) (u*y) := by
  unfold point
  rw [←map_smul]
  apply congrArg (Bd 0 (cut N f) 0).mkQ
  apply Subtype.ext
  change cut N u • rep N a x y = rep N a (u*x) (u*y)
  simp [rep,mul_left_comm]

theorem point_eq (p : DJet.Val f a) (l : a<N) (x y i j : k⟦X⟧) :
    point p l x y=point p l i j ↔ X^a ∣ x-i ∧ X^a ∣ y-j := by
  have eq : point p l x y-point p l i j=point p l (x-i) (y-j) := by
    unfold point
    rw [←map_sub]
    apply congrArg (Bd 0 (cut N f) 0).mkQ
    apply Subtype.ext
    change rep N a x y-rep N a i j = rep N a (x-i) (y-j)
    simp [rep,mul_sub]
  rw [←sub_eq_zero,eq,point,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact boundaries p l _ _

theorem transmit {j₀ : ℕ} (p : DJet.Val f a) (q : DJet.Val g j₀)
    (l : a<N) (l' : j₀<N) (r : b<N) (sum : a+j₀+b=2*N+d) (eh : h=X^b*w)
    (i : cut N g*cut N h=0) (j : cut N f*cut N h=0) (x y : k⟦X⟧) :
    edge f g h i j (point p l x y)=point q l' (X^(N-a)*(X^d*w*y)) (X^(N-a)*x) := by
  apply congrArg (Bd 0 (cut N g) 0).mkQ
  apply Subtype.ext
  change cross (cut N h) (rep N a x y)=_
  rw [eh]
  exact act l l' r sum w x y

end
end DFour.Label

namespace DFour.Label
noncomputable section
open PowerSeries Orders Profile
variable {k : Type*} [Field k] {N a b j₀ d : ℕ} {f g h w : k⟦X⟧}

section
variable {U V U' V' : Type*}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup U'] [AddCommGroup V']
  [Module (ModT k N) U] [Module (ModT k N) V]
  [Module (ModT k N) U'] [Module (ModT k N) V']

/-- An intrinsic predicate on two labeled linear maps. -/
def Reads (a j₀ d : ℕ) (W : k⟦X⟧) (A : U →ₗ[ModT k N] V) (B : V →ₗ[ModT k N] U) :=
  ∀ u v, A u=cut N ((X:k⟦X⟧)^(N-a)) • v → B v=cut N (X^(N-j₀+d)*W) • u

theorem transport {W : k⟦X⟧} {A : U →ₗ[ModT k N] V} {B : V →ₗ[ModT k N] U}
    {A' : U' →ₗ[ModT k N] V'} {B' : V' →ₗ[ModT k N] U'}
    (i : U ≃ₗ[ModT k N] U') (j : V ≃ₗ[ModT k N] V')
    (ha : ∀ u, j (A u)=A' (i u)) (hb : ∀ v, i (B v)=B' (j v))
    (ok : Reads a j₀ d W A B) : Reads a j₀ d W A' B' := by
  intro x y e
  obtain ⟨u,rfl⟩ := i.surjective x
  obtain ⟨v,rfl⟩ := j.surjective y
  rw [←ha,←map_smul] at e
  rw [←hb,ok _ _ (j.injective e),map_smul]

end

theorem recover (p : DJet.Val f a) (q : DJet.Val g j₀)
    (l : a<N) (l' : j₀<N) (r : b<N) (sum : a+j₀+b=2*N+d) (eh : h=X^b*w)
    (i : cut N g*cut N h=0) (j : cut N f*cut N h=0) (W : k⟦X⟧) :
    Reads a j₀ d W (edge f g h i j) (edge g f h j i) ↔ X^(N-b) ∣ w-W := by
  have δ : X^a ∣ X^(N-j₀+d)*(w-W) ↔ X^(N-b) ∣ w-W := by
    have h1 := cancel (DJet.Val.power (k:=k) (N-j₀+d)) (w-W) (N-b)
    rw [show N-j₀+d+(N-b)=a by omega] at h1
    exact h1
  rw [←δ]
  constructor
  · intro t
    have e := t (point p l 1 0) (point q l' (X^d*w*0) 1)
      (by rw [transmit p q l l' r sum eh,smul_point])
    rw [transmit q p l' l r (by omega : j₀+a+b=2*N+d) eh,smul_point,point_eq] at e
    convert e.1 using 1
    rw [pow_add]
    ring
  intro good u v e
  obtain ⟨x,y,rfl⟩ := onto p l u
  obtain ⟨m,n,rfl⟩ := onto q l' v
  rw [transmit p q l l' r sum eh,smul_point,point_eq] at e
  rw [transmit q p l' l r (by omega : j₀+a+b=2*N+d) eh,smul_point,point_eq]
  have shift (v : k⟦X⟧) (t : X^j₀ ∣ X^(N-a)*v) : X^a ∣ X^(N-j₀)*v := by
    have h₁ := cancel (DJet.Val.power (k:=k) (N-a)) v (a+j₀-N)
    have h₂ := cancel (DJet.Val.power (k:=k) (N-j₀)) v (a+j₀-N)
    rw [show N-a+(a+j₀-N)=j₀ by omega] at h₁
    rw [show N-j₀+(a+j₀-N)=a by omega] at h₂
    exact h₂.mpr (h₁.mp t)
  rw [←mul_sub,←mul_sub] at e
  have one := shift _ e.1
  have two := shift _ e.2
  constructor
  · convert dvd_sub (dvd_mul_of_dvd_left good x) (dvd_mul_of_dvd_left two (X^d*w)) using 1
    rw [pow_add];ring
  · convert dvd_sub (dvd_mul_of_dvd_left good y) one using 1
    rw [pow_add];ring

end
end DFour.Label

namespace DFour.Label
noncomputable section
open PowerSeries Orders Profile
variable {k : Type*} [Field k] {N a b d : ℕ} {f g h w : k⟦X⟧}

theorem scaleFits {u : k} (e : u≠0) (z : k) : Fits d (u^2*z) ↔ Fits d z := by
  constructor
  · rintro ⟨s,ds,r,hr⟩
    exact ⟨s,ds,r/u,by rw [div_pow,hr,mul_comm (u^2),mul_div_cancel_right₀ _ (pow_ne_zero _ e)]⟩
  rintro ⟨s,ds,r,hr⟩
  exact ⟨s,ds,u*r,by rw [mul_pow,hr]⟩

theorem compressed {u v : k⟦X⟧} (p : DJet.Val f a) (q : DJet.Val g a)
    (l : a<N) (r : b<N) (sum : a+a+b=2*N+d) (eh : h=X^b*w)
    (i : cut N g*cut N h=0) (j : cut N f*cut N h=0)
    (α : k) (prop : constantCoeff k v=α*constantCoeff k u)
    (nu : constantCoeff k u ≠ 0) :
    Fits d (constantCoeff k (u*v*w)) ↔
      ∃ W, Reads a a d W (edge f g h i j) (edge g f h j i) ∧ Fits d (α*constantCoeff k W) := by
  have eq : constantCoeff k (u*v*w)=(constantCoeff k u)^2*(α*constantCoeff k w) := by
    rw [map_mul,map_mul,prop];ring
  rw [eq,scaleFits nu]
  refine ⟨fun e => ⟨w,(recover p q l l r sum eh i j w).mpr (by simp),e⟩,?_⟩
  rintro ⟨W,hW,ok⟩
  have x := (recover p q l l r sum eh i j W).mp hW
  have cc := X_pow_dvd_iff.mp x 0 (by omega)
  rw [coeff_zero_eq_constantCoeff_apply,map_sub,sub_eq_zero] at cc
  rw [cc];exact ok

variable [NeZero (2:k)]
theorem two_smaller {u v : k⟦X⟧} (small : a<b)
    (hh : half (X^a*u) (X^a*v)=X^b*w) :
    constantCoeff k v=(-1)*constantCoeff k u := by
  have eq : X^a*(u+v)=X^b*(C k (2:k)*w) := by
    have t := congrArg (fun z => C k (2:k)*z) hh
    change C k (2:k)*(C k ((2:k)⁻¹)*(X^a*u+X^a*v))=_ at t
    rw [←mul_assoc,inv2,one_mul] at t
    rw [mul_add,t];ring
  have he := congrArg (coeff k a) eq
  rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,
    coeff_X_pow_mul',if_neg (not_le.mpr small),map_add] at he
  linear_combination he

omit [NeZero (2:k)] in
theorem half_smaller {u v : k⟦X⟧} (small : a<b)
    (hh : half (X^a*u) (X^b*w)=X^a*v) :
    constantCoeff k v=(2:k)⁻¹*constantCoeff k u := by
  have eq : X^a*(C k ((2:k)⁻¹)*u)+X^b*(C k ((2:k)⁻¹)*w)=X^a*v := by
    rw [←hh];unfold half;ring
  have he := congrArg (coeff k a) eq
  simp only [map_add,coeff_X_pow_mul',if_pos le_rfl,if_neg (not_le.mpr small),Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_C,add_zero] at he
  exact he.symm

end
end DFour.Label

namespace DFour.Label
noncomputable section
open Orders Profile PowerSeries
variable {k : Type*} [Field k] [NeZero (2:k)] {N a d : ℕ}
def Square (r : k) := ∃ s : k, s^2=r
def mono (a : ℕ) (u : k) := X^a*C k u

def Model (N a : ℕ) (y z h m : k) :=
  half (mono a y) (mono a z)=mono a h ∧
  DJet.Val (mono a y) a ∧ DJet.Val (mono a z) a ∧ DJet.Val (mono a h) a ∧
  Reaches N (a+a+a) 0 (mono a y) (mono a z) ∧
  (Reaches N (a+a+a+1) 0 (mono a y) (mono a z) ↔ Square m) ∧
  (Lifts N 0 (mono a y) (mono a z) ↔ Square m)

theorem model {y z h m : k} (ha : a<N) (e : a+a+a=2*N+(d+d)) (eq : y+z=2*h)
    (pm : y*z*h=m) (nz : m≠0) : Model N a y z h m := by
  have rel : half (mono a y) (mono a z)=mono a h := by
    unfold half mono
    rw [←mul_add,←map_add,eq,mul_left_comm,←map_mul,←mul_assoc,
      inv_mul_cancel₀ (NeZero.ne (2:k)),one_mul]
  have val (r : k) (p : r≠0) : DJet.Val (mono a r) a :=
    ⟨C k r,by rw [isUnit_iff_constantCoeff];simp [p],rfl⟩
  have prod : constantCoeff k (C k y*C k z*C k h)=m := by simpa using pm
  have test := lift_rule ha ha ha e (show mono a y=X^a*C k y from rfl)
    (show mono a z=X^a*C k z from rfl) rel (by rw [prod];exact nz)
  have fits : Fits (d+d) (constantCoeff k (C k y*C k z*C k h)) ↔ Square m := by
    rw [prod];exact ⟨fun ⟨_,_,t⟩ => t,fun t => ⟨d,rfl,t⟩⟩
  refine ⟨rel,val y (by intro l;apply nz;rw [←pm,l];ring),
    val z (by intro l;apply nz;rw [←pm,l];ring),val h (by intro l;apply nz;rw [←pm,l];ring),
    ⟨0,mono a y,mono a z,by simp,by simp,by simp,?_⟩,?_,test.2.trans fits⟩
  · rw [F,rel,zero_pow (by decide : 2≠0),zero_sub,dvd_neg,pow_add,pow_add]
    exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)) (dvd_mul_right _ _)
  · rw [e]
    exact test.1.trans fits

theorem three_pairs (ha : a<N) (e : a+a+a=2*N+(d+d)) (t : k) (ht : 1-t^2≠0) :
    Model N a (1+t) (1-t) 1 (1-t^2) ∧
    Model N a (1+t) (-2) ((t-1)*2⁻¹) (1-t^2) ∧
    Model N a (-2) (1+t) ((t-1)*2⁻¹) (1-t^2) := by
  have i := mul_inv_cancel₀ (NeZero.ne (2:k))
  refine ⟨model ha e (by ring) (by ring) ht,model ha e ?_ ?_ ht,model ha e ?_ ?_ ht⟩
  · linear_combination (1-t)*i
  · linear_combination (1-t^2)*i
  · linear_combination (1-t)*i
  · linear_combination (1-t^2)*i

theorem nonsquare_parameter {s : k} (h : ¬Square s) (e : s ≠ -1) :
    ∃ t : k, ¬Square (1-t^2) := by
  have u : 1+s≠0 := by intro q;apply e;linear_combination q
  refine ⟨(1-s)/(1+s),?_⟩
  rintro ⟨v,hv⟩
  have m : (1+s)^2*v^2=(1+s)^2-(1-s)^2 := by
    rw [hv,div_pow,mul_sub,mul_one,mul_div_cancel₀ _ (pow_ne_zero 2 u)]
  apply h
  refine ⟨(1+s)*v/2,?_⟩
  rw [div_pow,mul_pow,m,div_eq_iff (pow_ne_zero 2 (NeZero.ne (2:k)))]
  ring

theorem rational_pairs :
    Model 3 2 (1:ℚ) 1 1 1 ∧ Model 3 2 (3:ℚ) (-1) 1 (-3) ∧
    Model 3 2 (1:ℚ) (-2) (-(2:ℚ)⁻¹) 1 ∧ Model 3 2 (3:ℚ) (-2) (2:ℚ)⁻¹ (-3) ∧
    Model 3 2 (-2:ℚ) 1 (-(2:ℚ)⁻¹) 1 ∧ Model 3 2 (-2:ℚ) 3 (2:ℚ)⁻¹ (-3) ∧
    Square (1:ℚ) ∧ ¬Square (-3:ℚ) := by
  have a := three_pairs (by decide : 2<3) (by decide : 2+2+2=2*3+(0+0)) (0:ℚ) (by norm_num)
  have b := three_pairs (by decide : 2<3) (by decide : 2+2+2=2*3+(0+0)) (2:ℚ) (by norm_num)
  norm_num at a b ⊢
  refine ⟨a.1,b.1,a.2.1,b.2.1,a.2.2,b.2.2,⟨1,by norm_num⟩,?_⟩
  rintro ⟨v,hv⟩
  exact (not_lt_of_ge (sq_nonneg v)) (by rw [hv];norm_num)
end
end DFour.Label
namespace DFour.Label
noncomputable section
open PowerSeries Orders Profile
variable {k : Type*} [Field k] {N a b d : ℕ} {f g h w : k⟦X⟧}

variable [NeZero (2:k)]
theorem large {u s : k} (hu : u≠0) (hh : u^2≠1) (hs : ¬ Square s) :
    ∃ t : k, ¬ Square (1-t^2) := by
  by_cases e : s = -1
  · have ns : ¬ Square (s*u^2) := by
      rintro ⟨v,hv⟩
      exact hs ⟨v/u,by rw [div_pow,hv,mul_div_cancel_right₀ _ (pow_ne_zero 2 hu)]⟩
    refine nonsquare_parameter ns ?_
    intro h
    apply hh
    rw [e,neg_one_mul] at h
    exact neg_inj.mp h
  exact nonsquare_parameter hs e

omit [NeZero (2:k)] in
theorem tiny (h : ∀ x : k, x≠0 → x^2=1) {u v w : k}
    (hu : u≠0) (hv : v≠0) (nz : u+v≠0) :
    u*v*w=w := by
  have p : (u-v)*(u+v)=0 := by rw [mul_comm,←sq_sub_sq,h u hu,h v hv,sub_self]
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right nz)
  rw [←eq,←sq,h u hu,one_mul]

omit [NeZero (2:k)] in
theorem nontrivial {s : k} (hs : ¬Square s) : s≠0 := by
  intro h;exact hs ⟨0,by simp [h]⟩

end
end DFour.Label

#print axioms DFour.Label.onto
#print axioms DFour.Label.smul_point
#print axioms DFour.Label.point_eq
#print axioms DFour.Label.transmit
#print axioms DFour.Label.transport
#print axioms DFour.Label.recover
#print axioms DFour.Label.scaleFits
#print axioms DFour.Label.compressed
#print axioms DFour.Label.two_smaller
#print axioms DFour.Label.half_smaller
#print axioms DFour.Label.model
#print axioms DFour.Label.three_pairs
#print axioms DFour.Label.nonsquare_parameter
#print axioms DFour.Label.rational_pairs
#print axioms DFour.Label.large
#print axioms DFour.Label.tiny
#print axioms DFour.Label.nontrivial
