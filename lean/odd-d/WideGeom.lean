import ShiftSignal
namespace DFour.Odd.Wide
noncomputable section
open PowerSeries Orders Shift
variable {k : Type*} [Field k] {n a b c q j d r s t i m : ℕ}
variable {x y z p u v f g w : k⟦X⟧}

structure Tie (q n a b : ℕ) (y z : k⟦X⟧) : Prop where
  oz : DJet.Val z a
  oy : DJet.Val y b
  rel : a*q=b+b
  ab : a≤b
  bn : b<n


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

theorem fixed_product {Y Z : k⟦X⟧} (h : Tie q n a b y z)
    (dy : X^n ∣ Y-y) (dz : X^n ∣ Z-z) :
    X^(a+(n+b)) ∣ Z*(Y^2-Z^q)-z*(y^2-z^q) := by
  have oz := h.oz.close (h.ab.trans_lt h.bn) dz
  have ab := h.ab
  rw [show Z*(Y^2-Z^q)-z*(y^2-z^q)=
    Z*((Y^2-Z^q)-(y^2-z^q))+(Z-z)*(y^2-z^q) by ring]
  apply dvd_add
  · rw [pow_add];exact mul_dvd_mul (oz.dvd.mpr le_rfl) (tie_near h dy dz)
  apply dvd_trans (pow_dvd_pow _ (show a+(n+b)≤n+(b+b) by omega))
  rw [pow_add];apply mul_dvd_mul dz
  apply dvd_sub
  · rw [sq,pow_add];exact mul_dvd_mul (h.oy.dvd.mpr le_rfl) (h.oy.dvd.mpr le_rfl)
  rw [←h.rel,pow_mul]
  exact pow_dvd_pow_of_dvd (h.oz.dvd.mpr le_rfl) _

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
end DFour.Odd.Wide
namespace DFour.Odd.Wide
noncomputable section
open PowerSeries Orders Shift
variable {K : Type*} [Field K] {n l q m s i : ℕ} {A U L x : K⟦X⟧}

theorem geom (big : q+q≤l) (hl : l=(m+m)*q) (hn : l+q+q+s=n)
    (hn' : 0<q+s) (hA : IsUnit A) (hU : IsUnit U) :
    let z := X^(q+q)*A
    let y := X^(l+q)*U
    Tie (m+m+1) n (q+q) (l+q) y z ∧
    z*(y^2-z^(m+m+1))=X^(2*(l+q+q))*(A*(U^2-A^(m+m+1))) ∧
    z^m=X^l*A^m := by
  intro z y
  have rel : (q+q)*(m+m+1)=l+q+(l+q) := by rw [hl];ring
  have sub : y^2-z^(m+m+1)=X^(l+q+(l+q))*(U^2-A^(m+m+1)) := by
    unfold y z
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,rel,Nat.mul_two,←mul_sub]
  refine ⟨⟨⟨A,hA,rfl⟩,⟨U,hU,rfl⟩,rel,by omega,by omega⟩,?_,?_⟩
  · rw [sub,show 2*(l+q+q)=(q+q)+(l+q+(l+q)) by omega,pow_add _ (q+q)]
    unfold z;ring
  unfold z;rw [mul_pow,←pow_mul,show (q+q)*m=l by rw [hl];ring]

variable [NeZero (2:K)]

theorem short (big : q+q≤l) (hl : l=(m+m)*q) (hn : l+q+q+s=n) (hx : X^n ∣ x)
    (hA : IsUnit A) (hU : IsUnit U) (hi : i<q+s) (early : i<2*s)
    (val : DJet.Val (U^2-A^(m+m+1)) i) :
    Decides (m+m+1) n x (X^(l+q)*U) (X^(q+q)*A) False (2*(l+q+q)+i) := by
  obtain ⟨ht,eq,_⟩ := geom big hl hn (by omega) hA hU
  obtain ⟨u,hu,e⟩ := val
  rw [e,show A*(X^i*u)=X^i*(A*u) by ring,←mul_assoc,←pow_add] at eq
  have dec := finite_cancel hx ht (by omega : 2*(l+q+q)+i<q+q+(n+(l+q))) eq (hA.mul hu)
  simpa only [show ¬2*n≤2*(l+q+q)+i by omega,false_and] using dec

theorem repair (big : q+q≤l) (hl : l=(m+m)*q) (hn : l+q+q+s=n) (hn' : 0<q+s)
    (hx : X^n ∣ x) (hA : IsUnit A) (hU : IsUnit U)
    (hv : X^(q+s) ∣ U^2-A^(m+m+1)) :
    Arc (m+m+1) n x (X^(l+q)*U) (X^(q+q)*A) := by
  obtain ⟨ht,eq,_⟩ := geom big hl hn hn' hA hU
  apply full_cancel hx ht
  rw [eq,show q+q+(n+(l+q))=2*(l+q+q)+(q+s) by omega,pow_add]
  exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right hv _)

theorem outcome (big : q+q≤l) (hl : l=(m+m)*q) (hn : l+q+q+s=n)
    (sq : s<q) (hx : X^n ∣ x) (hA : IsUnit A) (hU : IsUnit U)
    (tie : U^2-A^(m+m+1)=(X^s)^2*L)
    {W : K⟦X⟧} (hw : X^(q-s) ∣ A*L-W) :
    Result (m+m+1) n (q-s) x (X^(l+q)*U) (X^(q+q)*A) W := by
  obtain ⟨ht,prod,_⟩ := geom big hl hn (by omega) hA hU
  rw [tie,show A*((X^s)^2*L)=X^(s*2)*(A*L) by rw [pow_mul];ring,
    ←mul_assoc,←pow_add,show 2*(l+q+q)+s*2=2*n by omega] at prod
  by_cases dv : X^(q-s) ∣ W
  · refine Or.inl ⟨dv,full_cancel hx ht ?_⟩
    rw [prod,show q+q+(n+(l+q))=2*n+(q-s) by omega,pow_add]
    exact mul_dvd_mul (dvd_refl _) (by simpa using dvd_add hw dv)
  obtain ⟨i,hi,e,he,hw'⟩ := DJet.truncated dv
  obtain ⟨u,hu⟩ := hw
  let E := e+X^(q-s-i)*u
  have cc : constantCoeff K E=constantCoeff K e := by
    simp [E,zero_pow (show q-s-i≠0 by omega)]
  have unit : IsUnit E := by rwa [isUnit_iff_constantCoeff,cc,←isUnit_iff_constantCoeff]
  have eq : A*L=X^i*E := by
    unfold E
    rw [mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le hi.le,←hw',←hu]
    ring
  rw [eq,←mul_assoc,←pow_add] at prod
  have test := finite_cancel hx ht (by omega : 2*n+i<q+q+(n+(l+q))) prod unit
  rw [Nat.add_sub_cancel_left,cc,and_iff_right (by omega : 2*n≤2*n+i)] at test
  exact Or.inr ⟨i,hi,e,he,hw',test⟩


end
end DFour.Odd.Wide
#print axioms DFour.Odd.Wide.tie_near
#print axioms DFour.Odd.Wide.fixed_product
#print axioms DFour.Odd.Wide.full_cancel
#print axioms DFour.Odd.Wide.finite_cancel
#print axioms DFour.Odd.Wide.geom
#print axioms DFour.Odd.Wide.short
#print axioms DFour.Odd.Wide.repair
#print axioms DFour.Odd.Wide.outcome
