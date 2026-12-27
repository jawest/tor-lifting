import EdgeGeom
namespace DFour.Odd.Edge
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] [NeZero (2:k)]
  {n a b m : ℕ} {x y z A U : k⟦X⟧}

theorem left_rule (va : a<n) (vb : b<n) (hA : IsUnit A) (hU : IsUnit U)
    (ez : z=X^a*A) (ey : y=X^b*U) (hx : X^n ∣ x) (lt : b+b<a*(m+m+1)) :
    Decides (m+m+1) n x y z
      (2*n≤a+(b+b) ∧ Even a ∧ ∃ w : k, w^2=constantCoeff k A) (a+(b+b)) := by
  have nz := isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp hA)
  have nu := isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp hU)
  have e := fixed_lead hx (mul_ne_zero nz (pow_ne_zero 2 nu))
    ((stable va vb hA hU ez ey).1 lt)
  suffices P : (2*n≤a+(b+b) ∧ Profile.Fits (a+(b+b)-2*n)
      (constantCoeff k A*(constantCoeff k U)^2)) ↔
      (2*n≤a+(b+b) ∧ Even a ∧ ∃ w : k, w^2=constantCoeff k A) by rwa [P] at e
  constructor
  · rintro ⟨ge,j,he,w,hw⟩
    exact ⟨ge,⟨n+j-b,by omega⟩,w/constantCoeff k U,
      by rw [div_pow,hw,mul_div_cancel_right₀ _ (pow_ne_zero 2 nu)]⟩
  rintro ⟨ge,⟨i,hi⟩,w,hw⟩
  exact ⟨ge,i+b-n,by omega,w*constantCoeff k U,by rw [mul_pow,hw]⟩

theorem right_rule (va : a<n) (vb : b<n) (hA : IsUnit A) (hU : IsUnit U)
    (ez : z=X^a*A) (ey : y=X^b*U) (hx : X^n ∣ x) (lt : a*(m+m+1)<b+b) :
    Decides (m+m+1) n x y z (2*n≤2*(a*(m+1)) ∧ Bare.Minus k) (2*(a*(m+1))) := by
  have nz := isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp hA)
  have e := fixed_lead hx (neg_ne_zero.mpr (mul_ne_zero nz (pow_ne_zero _ nz)))
    ((stable va vb hA hU ez ey).2 lt)
  have ed : a+a*(m+m+1)=2*(a*(m+1)) := by ring
  have ec : constantCoeff k A*(constantCoeff k A)^(m+m+1)=(constantCoeff k A^(m+1))^2 := by
    rw [←pow_mul,show (m+1)*2=m+m+1+1 by omega,pow_succ' _ (m+m+1)]
  rw [ed,ec] at e
  suffices P : (2*n≤2*(a*(m+1)) ∧ Profile.Fits (2*(a*(m+1))-2*n)
    (-(constantCoeff k A^(m+1))^2)) ↔ (2*n≤2*(a*(m+1)) ∧ Bare.Minus k) by rwa [P] at e
  constructor
  · rintro ⟨ge,_,_,w,hw⟩
    exact ⟨ge,w/(constantCoeff k A^(m+1)),by
      rw [div_pow,hw,neg_div,div_self (pow_ne_zero _ (pow_ne_zero _ nz))]⟩
  rintro ⟨ge,w,hw⟩
  exact ⟨ge,a*(m+1)-n,by omega,w*(constantCoeff k A^(m+1)),by rw [mul_pow,hw,neg_one_mul]⟩

omit [NeZero (2:k)] in
theorem zero_z (hx : X^n ∣ x) (hz : X^n ∣ z) (y : k⟦X⟧) (q : ℕ) :
    Arc q n x y z :=
  ⟨0,y,0,by simpa using hx,by simp,by simpa using hz,by simp [F]⟩

end
end DFour.Odd.Edge
#print axioms DFour.Odd.Edge.left_rule
#print axioms DFour.Odd.Edge.right_rule
#print axioms DFour.Odd.Edge.zero_z
