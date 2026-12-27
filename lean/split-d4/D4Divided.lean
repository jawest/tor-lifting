import D4Orders

/-! Length-N split D4 with invisible x, all three factors visible, and
total valuation 2*N+d. The determinant test concerns lifted presentations
of the three divided arrows modulo the precision left at their targets. -/
namespace DFour.Profile
noncomputable section
open PowerSeries Orders

variable {k : Type*} [Field k] {N a b c d : ℕ}

/-- A lifted matrix. Only its specified truncation is used. -/
structure M (k : Type*) [Field k] where
  A : k⟦X⟧
  B : k⟦X⟧
  C₁ : k⟦X⟧
  D : k⟦X⟧

def mul (P Q : M k) : M k :=
  ⟨P.A*Q.A+P.B*Q.C₁,P.A*Q.B+P.B*Q.D,P.C₁*Q.A+P.D*Q.C₁,P.C₁*Q.B+P.D*Q.D⟩
def det (P : M k) := P.A*P.D-P.B*P.C₁
def vol (P : M k) := constantCoeff k (det P)
def divided (d : ℕ) (u : k⟦X⟧) : M k := ⟨0,X^d*u,1,0⟩
def digit (d : ℕ) (P : M k) := -(coeff k d (det P))

theorem det_mul (P Q : M k) : det (mul P Q)=det P * det Q := by
  simp only [mul,det]
  ring

/-- One frame calculation on cycle representatives, even before truncating.
The entries of the two coordinate pairs are taken modulo T^a and T^b. -/
theorem raw (s i : ℕ) (u : k⟦X⟧) (v : V k⟦X⟧) :
    cross (X^(s+i+d)*u) (X^s*v.1,v.2) =
      (X^i*(X^s*(X^d*u*v.2)),X^s*v.1) := by
  apply Prod.ext <;> simp [cross,mat,pow_add]
  ring

theorem depths (ha : a<N) (hb : b<N) (hc : c<N) (h : a+b+c=2*N+d) :
    c=N-a+(N-b)+d ∧ b=(N-a)+(a+b-N) ∧ a+b-N=d+(N-c) ∧ d<a+b-N := by omega

def Trunc (s b : ℕ) (P Q : M k) :=
  (X^b ∣ X^s*(P.A-Q.A)) ∧ (X^b ∣ X^s*(P.B-Q.B)) ∧
  (X^b ∣ X^s*(P.C₁-Q.C₁)) ∧ (X^b ∣ X^s*(P.D-Q.D))

theorem det_prec {s : ℕ} {P Q : M k} (h : Trunc s b P Q) (le : s≤b) :
    X^(b-s) ∣ det P-det Q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have drop (x : k⟦X⟧) (e : X^b ∣ X^s*x) : X^(b-s) ∣ x :=
    (cancel (DJet.Val.power s) _ _).mp (by rwa [Nat.add_sub_of_le le])
  rw [show det P-det Q=(P.A-Q.A)*P.D+Q.A*(P.D-Q.D)-
      ((P.B-Q.B)*P.C₁+Q.B*(P.C₁-Q.C₁)) by unfold det;ring]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (drop _ h₁) _) (dvd_mul_of_dvd_right (drop _ h₄) _))
    (dvd_add (dvd_mul_of_dvd_left (drop _ h₂) _) (dvd_mul_of_dvd_right (drop _ h₃) _))

theorem coefficient {s : ℕ} {P Q : M k} (h : Trunc s b P Q) (e : d+s<b) :
    digit d P=digit d Q := by
  have z := X_pow_dvd_iff.mp (det_prec h (by omega)) d (by omega)
  rw [map_sub,sub_eq_zero] at z
  unfold digit
  rw [z]

theorem transformed {s : ℕ} {P : M k} {u : k⟦X⟧} {L R : M k}
    (h : Trunc s b P (mul (mul L (divided d u)) R)) (e : d+s<b) :
    digit d P=vol L * constantCoeff k u * vol R := by
  rw [coefficient h e, digit,det_mul,det_mul,
    show det (divided d u) = -(X^d*u) by simp [divided,det],
    show det L * -(X^d*u) * det R = -(X^d*(det L*u*det R)) by ring,
    map_neg,neg_neg,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_mul,map_mul]
  rfl
end
end DFour.Profile

namespace DFour.Profile
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {N a b c d : ℕ}
/-- The forward frame P and reverse frame Q at one vertex. Since the
readout uses a leading determinant, only the residue inverse condition enters. -/
structure BasisPair (k : Type*) [Field k] where
  toM : M k
  back : M k
  ok : vol toM * vol back = 1

def Presents (N a b d : ℕ) (u : k⟦X⟧) (i j : BasisPair k) (P : M k) :=
  Trunc (N-a) b P (mul (mul j.toM (divided d u)) i.back)

theorem triangle {i j o : BasisPair k} {P Q S : M k} {u v w : k⟦X⟧}
    (ha : a<N) (hb : b<N) (hc : c<N) (h : a+b+c=2*N+d)
    (p : Presents N a b d w i j P)
    (q : Presents N b c d u j o Q)
    (s : Presents N c a d v o i S) :
    digit d P * digit d Q * digit d S = constantCoeff k (u*v*w) := by
  rw [transformed p (by omega),transformed q (by omega),transformed s (by omega),map_mul,map_mul]
  calc
    _ = (vol i.toM * vol i.back)*(vol j.toM * vol j.back)*(vol o.toM * vol o.back)*
        (constantCoeff k u * constantCoeff k v * constantCoeff k w) := by ring
    _ = _ := by rw [i.ok,j.ok,o.ok,one_mul,one_mul,one_mul]

theorem positive {i j o : BasisPair k} {P Q S : M k} {r : k}
    (p : Presents 9 7 8 4 (C k ((2:k)⁻¹)*(1+X*C k r)) i j P)
    (q : Presents 9 8 7 4 1 j o Q)
    (s : Presents 9 7 7 4 (C k r) o i S) :
    digit 4 P * digit 4 Q * digit 4 S = r*(2:k)⁻¹ := by
  rw [triangle (by decide : 7<9) (by decide : 8<9) (by decide : 7<9)
    (by decide : 7+8+7=2*9+4) p q s]
  simp

end
end DFour.Profile


namespace DFour.Profile
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {N a b c d : ℕ}

theorem lead_same {x y u : k⟦X⟧} (e : x=X^a*u) (l : a<N) (s : X^N ∣ y-x) :
    ∃ v, y=X^a*v ∧ constantCoeff k v=constantCoeff k u := by
  obtain ⟨j,hj⟩ := dvd_trans (pow_dvd_pow X (show a+1≤N from l)) s
  refine ⟨u+X*j,?_,by simp⟩
  rw [sub_eq_iff_eq_add.mp hj,e,pow_succ]
  ring

theorem first_coeff {x u : k⟦X⟧} (nu : constantCoeff k u≠0)
    (eq : X^(2*N+d+1) ∣ x^2-X^(2*N+d)*u) :
    ∃ r : ℕ, d=r+r ∧ ∃ t : k, t^2=constantCoeff k u := by
  obtain ⟨w,hw⟩ := eq
  have h : x^2=X^(2*N+d)*(u+X*w) := by rw [sub_eq_iff_eq_add.mp hw,pow_succ];ring
  have p : DJet.Val (x^2) (2*N+d) :=
    ⟨u+X*w,by rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero];simpa using nu,h⟩
  obtain ⟨j,q⟩ := DJet.finite_val (x:=x) (by
    intro hx
    have z : X^(2*N+d+1) ∣ x^2 := by rw [hx];simp
    exact (Nat.not_succ_le_self _) (p.dvd.mp z))
  have m := p.unique (by rw [sq];exact q.mul q : DJet.Val (x^2) (j+j))
  obtain ⟨v,_,rfl⟩ := q
  rw [sq,mul_mul_mul_comm,←pow_add,←m] at h
  have hx := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h
  exact ⟨j-N,by omega,constantCoeff k v,by
    simpa [sq] using congrArg (constantCoeff k) hx⟩

def Fits (d : ℕ) (u : k) := ∃ r : ℕ, d=r+r ∧ ∃ t : k, t^2=u

theorem lift_rule [NeZero (2:k)] {y z u v w : k⟦X⟧}
    (ha : a<N) (hb : b<N) (hc : c<N) (h : a+b+c=2*N+d)
    (y0 : y=X^a*u) (z0 : z=X^b*v) (w0 : half y z=X^c*w)
    (nu : constantCoeff k (u*v*w)≠0) :
    let good := Fits d (constantCoeff k (u*v*w))
    (Reaches N (2*N+d+1) 0 y z ↔ good) ∧ (Lifts N 0 y z ↔ good) := by
  intro good
  have toFin : Lifts N 0 y z → Reaches N (2*N+d+1) 0 y z := by
    rintro ⟨x,Y,Z,i,j,k,hx⟩
    exact ⟨x,Y,Z,i,j,k,by rw [hx]; exact dvd_zero _⟩
  have need : Reaches N (2*N+d+1) 0 y z → good := by
    rintro ⟨x,Y,Z,_,dy,dz,eq⟩
    have dh : X^N ∣ half Y Z-half y z := by
      unfold half
      rw [←mul_sub,add_sub_add_comm]
      exact dvd_mul_of_dvd_right (dvd_add dy dz) _
    obtain ⟨U,hy,Uy⟩ := lead_same y0 ha dy
    obtain ⟨V,hz,Vz⟩ := lead_same z0 hb dz
    obtain ⟨W,hw,Wh⟩ := lead_same w0 hc dh
    have val : constantCoeff k (U*V*W)=constantCoeff k (u*v*w) := by
      simp only [map_mul,Uy,Vz,Wh]
    have prod : Y*Z*half Y Z=X^(2*N+d)*(U*V*W) := by
      rw [hw,hy,hz,←h,pow_add,pow_add];ring
    rw [F,prod] at eq
    unfold good
    rw [←val]
    exact first_coeff (by rw [val];exact nu) eq
  have arc : good → Lifts N 0 y z := by
    rintro ⟨r,hd,t,ht⟩
    obtain ⟨s,_,hs⟩ := DJet.root_series (u*v*w) (r:=t)
      (by intro ht0;apply nu;rw [←ht,ht0];simp) ht
    refine ⟨X^(N+r)*s,y,z,by rw [sub_zero]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _,by simp,by simp,?_⟩
    rw [F,w0,y0,z0,mul_pow,hs,←pow_mul,show (N+r)*2=a+b+c by omega,pow_add,pow_add]
    ring
  exact ⟨⟨need,toFin ∘ arc⟩,⟨need ∘ toFin,arc⟩⟩
end
end DFour.Profile

namespace DFour.Profile
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {N a b c d : ℕ}

def rep (N a : ℕ) (u v : k⟦X⟧) : V (ModT k N) := (cut N (X^(N-a)*u),cut N v)

theorem cycles {f : k⟦X⟧} (h : DJet.Val f a) (ha : a<N) (w : V (ModT k N)) :
    DFour.d 0 (cut N f) 0 w=0 ↔ ∃ u v, rep N a u v=w := by
  have zero (u : k⟦X⟧) : cut N f*cut N u=0 ↔ X^(N-a) ∣ u := by
    rw [←map_mul,null_iff]
    simpa only [Nat.add_sub_of_le ha.le] using cancel h u (N-a)
  constructor
  · obtain ⟨A,B⟩ := w
    have onto : Function.Surjective (cut (k:=k) N) := Ideal.Quotient.mk_surjective
    obtain ⟨u,rfl⟩ := onto A
    obtain ⟨v,rfl⟩ := onto B
    intro hw
    have i : -(cut N f)*cut N u+0*cut N v=0 := congrArg Prod.snd hw
    obtain ⟨x,hx⟩ := (zero u).mp (by linear_combination -i)
    exact ⟨x,v,by rw [hx];rfl⟩
  · rintro ⟨u,v,rfl⟩
    have i := (zero _).mpr (dvd_mul_right _ u)
    apply Prod.ext
    · change 0*_+ -(0:ModT k N)*_=0
      ring
    · change -(cut N f)*cut N (X^(N-a)*u)+0*cut N v=0
      linear_combination -i

theorem boundaries {f : k⟦X⟧} (h : DJet.Val f a) (ha : a<N) (u v : k⟦X⟧) :
    (∃ w, DFour.e 0 (cut N f) 0 w=rep N a u v) ↔ X^a ∣ u ∧ X^a ∣ v := by
  have i : cut N (X^(N-a)*u)=0 ↔ X^a ∣ u := by
    rw [null_iff]
    simpa only [Nat.sub_add_cancel ha.le] using cancel (DJet.Val.power (k:=k) (N-a)) u a
  rw [←i,←mod_div h ha.le]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨by simpa [rep,DFour.e,mat] using congrArg Prod.fst hw.symm,
      w.1, by simpa [rep,DFour.e,mat] using congrArg Prod.snd hw.symm⟩
  · rintro ⟨hu,w,hw⟩
    exact ⟨(w,0),by simp [rep,DFour.e,mat,hu,hw]⟩

theorem act (ha : a<N) (hb : b<N) (hc : c<N) (h : a+b+c=2*N+d)
    (U u v : k⟦X⟧) :
    cross (cut N (X^c*U)) (rep N a u v) =
      rep N b (X^(N-a)*(X^d*U*v)) (X^(N-a)*u) := by
  rw [(depths ha hb hc h).1]
  apply Prod.ext <;> simp [cross,mat,rep,pow_add]
  ring
end
end DFour.Profile

namespace DFour.Profile
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] [NeZero (2:k)] {N a b c d : ℕ}

theorem readout {i j o : BasisPair k} {P Q S : M k} {y z u v w : k⟦X⟧}
    (ha : a<N) (hb : b<N) (hc : c<N) (h : a+b+c=2*N+d)
    (y0 : y=X^a*u) (z0 : z=X^b*v) (w0 : half y z=X^c*w)
    (nu : constantCoeff k (u*v*w)≠0)
    (p : Presents N a b d w i j P)
    (q : Presents N b c d u j o Q)
    (s : Presents N c a d v o i S) :
    let good := Fits d (digit d P * digit d Q * digit d S)
    (Reaches N (2*N+d+1) 0 y z ↔ good) ∧ (Lifts N 0 y z ↔ good) := by
  rw [triangle ha hb hc h p q s]
  exact lift_rule ha hb hc h y0 z0 w0 nu

theorem nine {r : k} (hr : r≠0) :
    let z := X^8*C k r
    Reaches 9 22 0 (X^7) z ∧
    (Reaches 9 23 0 (X^7) z ↔ ∃ t : k,t^2=r*(2:k)⁻¹) ∧
    (Lifts 9 0 (X^7) z ↔ ∃ t : k,t^2=r*(2:k)⁻¹) := by
  intro z
  let w := C k ((2:k)⁻¹)*(1+X*C k r)
  have eq : half (X^7) z=X^7*w := by unfold half z w;ring
  have cc : constantCoeff k (1*C k r*w)=r*(2:k)⁻¹ := by simp [w]
  have h := lift_rule (by decide : 7<9) (by decide : 8<9) (by decide : 7<9)
    (by decide : 7+8+7=2*9+4) (mul_one ((X:k⟦X⟧)^7)).symm
    (show z=X^8*C k r from rfl) eq (by rw [cc];exact mul_ne_zero hr (inv_ne_zero (NeZero.ne _)))
  have fits : Fits 4 (constantCoeff k (1*C k r*w)) ↔ ∃ t : k,t^2=r*(2:k)⁻¹ := by
    rw [cc]
    exact ⟨fun ⟨_,_,q⟩ => q,fun q => ⟨2,rfl,q⟩⟩
  refine ⟨⟨0,X^7,z,by simp,by simp,by simp,?_⟩,h.1.trans fits,h.2.trans fits⟩
  rw [F,zero_pow (by decide : 2≠0),zero_sub,dvd_neg,eq]
  exact ⟨C k r*w,by unfold z;ring⟩
end
end DFour.Profile

#print axioms DFour.Profile.det_mul
#print axioms DFour.Profile.raw
#print axioms DFour.Profile.depths
#print axioms DFour.Profile.det_prec
#print axioms DFour.Profile.coefficient
#print axioms DFour.Profile.transformed
#print axioms DFour.Profile.triangle
#print axioms DFour.Profile.positive
#print axioms DFour.Profile.lead_same
#print axioms DFour.Profile.first_coeff
#print axioms DFour.Profile.lift_rule
#print axioms DFour.Profile.cycles
#print axioms DFour.Profile.boundaries
#print axioms DFour.Profile.act
#print axioms DFour.Profile.readout
#print axioms DFour.Profile.nine
