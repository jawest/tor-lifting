import D4Divided

/-! Odd D after a signed finite cover.  In applications q=2m-1.
The arc and finite-lifting predicates are on the ORIGINAL equation. -/
namespace DFour.Odd
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b c q j d r s t i m : ℕ}
variable {x y z p u v f g w : k⟦X⟧}

def F (q : ℕ) (x y z : k⟦X⟧) := x^2-z*(y^2-z^q)
def Arc (q n : ℕ) (x y z : k⟦X⟧) :=
  ∃ Q Y Z, X^n ∣ Q-x ∧ X^n ∣ Y-y ∧ X^n ∣ Z-z ∧ F q Q Y Z=0
def At (q n m : ℕ) (x y z : k⟦X⟧) :=
  ∃ Q Y Z, X^n ∣ Q-x ∧ X^n ∣ Y-y ∧ X^n ∣ Z-z ∧ X^m ∣ F q Q Y Z
def Decides (q n : ℕ) (x y z : k⟦X⟧) (P : Prop) (L : ℕ) :=
  (Arc q n x y z ↔ P) ∧ ∀ M, At q n M x y z ↔ M≤L ∨ P

/-- Leading terms cancel, at the indicated visible orders. -/
structure Tie (q n a b : ℕ) (y z : k⟦X⟧) : Prop where
  oz : DJet.Val z a
  oy : DJet.Val y b
  rel : a*q=b+b
  ab : a≤b
  bn : b<n
  cancel : X^(b+b+1) ∣ y^2-z^q

def Signed (q b : ℕ) (y z p : k⟦X⟧) :=
  p^2=z^q ∧ X^(b+1) ∣ y-p ∧ DJet.Val (y+p) b

theorem split_eq (h : Signed q b y z p) :
    F q x y z = x^2-z*(y+p)*(y-p) := by
  unfold F
  rw [←h.1];ring

theorem pow_near {Z : k⟦X⟧} (dz : X^a ∣ z) (dZ : X^a ∣ Z)
    (h : X^n ∣ Z-z) (l : ℕ) :
    X^(n+a*l) ∣ Z^(l+1)-z^(l+1) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    rw [show Z^(l+1+1)-z^(l+1+1)=(Z-z)*Z^(l+1)+z*(Z^(l+1)-z^(l+1)) by ring]
    apply dvd_add
    · rw [pow_add,pow_mul]
      exact mul_dvd_mul h (pow_dvd_pow_of_dvd dZ _)
    rw [show n+a*(l+1)=a+(n+a*l) by ring,pow_add]
    exact mul_dvd_mul dz ih

theorem tie_near {Y Z : k⟦X⟧} (h : Tie q n a b y z)
    (dy : X^n ∣ Y-y) (dz : X^n ∣ Z-z) :
    X^(n+b) ∣ (Y^2-Z^q)-(y^2-z^q) := by
  have dy0 := h.oy.dvd.mpr le_rfl
  have dz0 := h.oz.dvd.mpr le_rfl
  have dY := (h.oy.close h.bn dy).dvd.mpr le_rfl
  have dZ := (h.oz.close (h.ab.trans_lt h.bn) dz).dvd.mpr le_rfl
  rw [sub_sub_sub_comm,show Y^2-y^2=(Y-y)*(Y+y) by ring]
  apply dvd_sub
  · rw [pow_add];exact mul_dvd_mul dy (dvd_add dY dy0)
  cases q with
  | zero => simp
  | succ l =>
    have rel := h.rel
    have ab := h.ab
    rw [Nat.mul_succ] at rel
    exact dvd_trans (pow_dvd_pow _ (by omega : n+b≤n+a*l)) (pow_near dz0 dZ dz l)

variable [NeZero (2:k)]

theorem sign_exists (h : Tie q n a b y z) : ∃ p, Signed q b y z p := by
  obtain ⟨Z,_,ez⟩ := h.oz
  obtain ⟨Y,iY,ey⟩ := h.oy
  have e0 : z^q=X^(b+b)*Z^q := by rw [ez,mul_pow,←pow_mul,h.rel]
  have first : constantCoeff k Y ^2=constantCoeff k (Z^q) := by
    have dv := h.cancel
    rw [e0,ey,mul_pow,←pow_mul,Nat.mul_two,←mul_sub,cancel (DJet.Val.power (b+b))] at dv
    have e := X_pow_dvd_iff.mp dv 0 (by decide)
    rwa [coeff_zero_eq_constantCoeff_apply,map_sub,map_pow,sub_eq_zero] at e
  have ny := isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp iY)
  obtain ⟨P,cP,rP⟩ := DJet.root_series (Z^q) ny first
  refine ⟨X^b*P,by rw [mul_pow,←pow_mul,Nat.mul_two,rP,e0],?_,?_⟩
  · rw [ey,←mul_sub,pow_succ]
    apply mul_dvd_mul_left
    rw [X_dvd_iff,map_sub,cP,sub_self]
  refine ⟨Y+P,?_,by rw [ey,mul_add]⟩
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,map_add,cP,←two_mul]
  exact mul_ne_zero (NeZero.ne _) ny

omit [NeZero (2:k)] in
theorem sign_stable {Y Z P : k⟦X⟧} (h : Tie q n a b y z)
    (d : Signed q b y z p) (d' : Signed q b Y Z P)
    (dy : X^n ∣ Y-y) (dz : X^n ∣ Z-z) : X^n ∣ P-p := by
  have hi := h.bn
  have dp : X^(b+1) ∣ P-y := by
    rw [show P-y=(Y-y)-(Y-P) by ring]
    exact dvd_sub (dvd_trans (pow_dvd_pow _ hi) dy) d'.2.1
  have op : DJet.Val (P+p) b :=
    d.2.2.close (by omega : b<b+1) (by rwa [add_sub_add_right_eq_sub])
  rw [←cancel op,add_comm,mul_comm,show (P-p)*(P+p)=P^2-p^2 by ring,d.1,d'.1]
  have zn := h.oz.dvd.mpr le_rfl
  have zN := (h.oz.close (h.ab.trans_lt hi) dz).dvd.mpr le_rfl
  cases q with
  | zero => simp
  | succ l =>
    have rel := h.rel
    have ab := h.ab
    rw [Nat.mul_succ] at rel
    exact dvd_trans (pow_dvd_pow _ (by omega : n+b≤n+a*l)) (pow_near zn zN dz l)

end
end DFour.Odd

namespace DFour.Odd
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b c q j d r s t i m : ℕ}
variable {x y z p u v f g w : k⟦X⟧}

/-- Changes in all three variables are allowed. In this lemma only
the product part is compared. -/
theorem fixed_product {Y Z : k⟦X⟧} (h : Tie q n a b y z)
    (dy : X^n ∣ Y-y) (dz : X^n ∣ Z-z) :
    X^(a+(n+b)) ∣ Z*(Y^2-Z^q)-z*(y^2-z^q) := by
  have oz := h.oz.close (h.ab.trans_lt h.bn) dz
  have ab := h.ab
  rw [show Z*(Y^2-Z^q)-z*(y^2-z^q)=
    Z*((Y^2-Z^q)-(y^2-z^q))+(Z-z)*(y^2-z^q) by ring]
  apply dvd_add
  · rw [pow_add];exact mul_dvd_mul (oz.dvd.mpr le_rfl) (tie_near h dy dz)
  apply dvd_trans (pow_dvd_pow _ (show a+(n+b)≤n+(b+b+1) by omega))
  rw [pow_add];exact mul_dvd_mul dz h.cancel

variable [NeZero (2:k)]

theorem full_cancel (hx : X^n ∣ x) (h : Tie q n a b y z)
    (deep : X^(a+(n+b)) ∣ z*(y^2-z^q)) : Arc q n x y z := by
  have dv := (Orders.cancel h.oz (y^2-z^q) (n+b)).mp deep
  obtain ⟨U,iU,eu⟩ := h.oy
  obtain ⟨Y,dY,eq⟩ := DJet.correct (g:=-(z^q)) h.bn U iU eu (by rwa [←sub_eq_add_neg])
  have he : Y^2=z^q := by linear_combination eq
  exact ⟨0,Y,z,by simpa using hx,dY,by simp,by simp [F,he]⟩

theorem finite_cancel {H : ℕ} {L : k⟦X⟧}
    (hx : X^n ∣ x) (h : Tie q n a b y z)
    (lt : H<a+(n+b)) (eq : z*(y^2-z^q)=X^H*L) (unit : IsUnit L) :
    Decides q n x y z (2*n≤H ∧ Profile.Fits (H-2*n) (constantCoeff k L)) H := by
  let P := 2*n≤H ∧ Profile.Fits (H-2*n) (constantCoeff k L)
  have nz := isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp unit)
  have need : At q n (H+1) x y z → P := by
    rintro ⟨Q,Y,Z,dx,dy,dz,o⟩
    have sqr : X^(H+1) ∣ Q^2-X^H*L := by
      rw [←eq,show Q^2-z*(y^2-z^q)=
        F q Q Y Z+(Z*(Y^2-Z^q)-z*(y^2-z^q)) by unfold F;ring]
      exact dvd_add o (dvd_trans (pow_dvd_pow _ lt) (fixed_product h dy dz))
    have ge : 2*n≤H := by
      by_contra bad
      have v : X^n ∣ Q := by simpa using dvd_add dx hx
      have w : X^(H+1) ∣ Q^2 := by
        apply dvd_trans (pow_dvd_pow _ (by omega : H+1≤n+n))
        rw [pow_add,sq];exact mul_dvd_mul v v
      have high : X^(H+1) ∣ X^H*L := by simpa using dvd_sub w sqr
      have := (DJet.Val.power H (k:=k)).dvd.mp (DJet.drop_unit unit high)
      omega
    refine ⟨ge,Profile.first_coeff (x:=Q) (N:=n) (d:=H-2*n) nz ?_⟩
    rwa [show 2*n+(H-2*n)=H by omega]
  have lift : P → Arc q n x y z := by
    rintro ⟨ge,j,hj,v,hv⟩
    obtain ⟨R,_,hR⟩ := DJet.root_series L (r:=v)
      (by intro g;apply nz;rw [←hv,g];simp) hv
    refine ⟨X^(n+j)*R,y,z,dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) hx,
      by simp,by simp,?_⟩
    rw [F,eq,mul_pow,hR,←pow_mul,show (n+j)*2=H by omega,sub_self]
  have reach (M : ℕ) : Arc q n x y z → At q n M x y z := by
    rintro ⟨Q,Y,Z,dx,dy,dz,g⟩
    exact ⟨Q,Y,Z,dx,dy,dz,by rw [g];exact dvd_zero _⟩
  refine ⟨⟨need ∘ reach _,lift⟩,fun M => ⟨?_,?_⟩⟩
  · rintro ⟨Q,Y,Z,dx,dy,dz,g⟩
    by_cases le : M≤H
    · exact Or.inl le
    exact Or.inr (need ⟨Q,Y,Z,dx,dy,dz,dvd_trans (pow_dvd_pow _ (by omega)) g⟩)
  rintro (le|ok)
  · refine ⟨0,y,z,by simpa using hx,by simp,by simp,?_⟩
    rw [F,zero_pow (by decide : (2:ℕ)≠0),zero_sub,dvd_neg,eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ le) _
  exact reach M (lift ok)

end
end DFour.Odd


#print axioms DFour.Odd.split_eq
#print axioms DFour.Odd.pow_near
#print axioms DFour.Odd.tie_near
#print axioms DFour.Odd.sign_exists
#print axioms DFour.Odd.sign_stable
#print axioms DFour.Odd.fixed_product
#print axioms DFour.Odd.full_cancel
#print axioms DFour.Odd.finite_cancel
