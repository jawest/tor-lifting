import AToricSymDepth419

namespace AToricScalarArc419
open PowerSeries AToricSymTests419 AToricSymFormalArc419
universe u
variable (k : Type u) [Field k] (p : Bounds)

theorem extract (c : k) (x : PowerSeries k)
    (h : (X : PowerSeries k)^p.n ∣ x-C k c*X^p.b) :
    ∃ u : PowerSeries k, x=X^p.b*u ∧ constantCoeff k u=c := by
  obtain ⟨w,hw⟩ := h
  have hpow : (X : PowerSeries k)^p.n = X^p.b*X^p.e :=
    pow_add X p.b p.e
  refine ⟨C k c+X^p.e*w,?_,?_⟩
  · rw [hpow] at hw
    linear_combination hw
  · simp [zero_pow (Nat.ne_of_gt p.he)]

theorem xy_coeff (c : k) (x y : PowerSeries k)
    (hx : (X : PowerSeries k)^p.n ∣ x-C k c*X^p.b)
    (hy : (X : PowerSeries k)^p.n ∣ y-C k c*X^p.b) :
    coeff k (2*p.b) (x*y) = c^2 := by
  obtain ⟨u,hu,hu'⟩ := extract k p c x hx
  obtain ⟨v,hv,hv'⟩ := extract k p c y hy
  have h : x*y=(X : PowerSeries k)^(2*p.b)*(u*v) := by
    rw [hu,hv,two_mul,pow_add]
    ring
  rw [h,coeff_X_pow_mul']
  simp [coeff_zero_eq_constantCoeff_apply,hu',hv',pow_two]

theorem scalar_arc_iff (c : k) : formalArc k p c ↔ c^2=1 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    rw [← xy_coeff k p c x y hx hy,h,leading_power k p z hz]
  · intro h
    refine ⟨C k c*X^p.b,C k c*X^p.b,X^p.q,?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · have he : (C k c)^2=1 := by rw [← map_pow,h,map_one]
      calc (C k c*X^p.b)*(C k c*X^p.b) = (C k c)^2*(X : PowerSeries k)^(2*p.b) := by
            rw [two_mul,pow_add]
            ring
        _ = (X^p.q)^p.m := by rw [← pow_mul,q_times_m,he,one_mul]

/-- The three leading coefficients remain individually nonzero for every
nonzero parameter. Thus the orders are the same for any two such jets. -/
theorem visible_xy (c : k) (hc : c ≠ 0) (x : PowerSeries k)
    (hx : (X : PowerSeries k)^p.n ∣ x-C k c*X^p.b) :
    coeff k p.b x ≠ 0 ∧ ∀ i < p.b, coeff k i x = 0 := by
  obtain ⟨u,hu,hc'⟩ := extract k p c x hx
  constructor
  · rw [hu,coeff_X_pow_mul']
    simpa [coeff_zero_eq_constantCoeff_apply,hc'] using hc
  · intro i hi
    rw [hu,coeff_X_pow_mul',if_neg (Nat.not_le_of_gt hi)]

#print axioms extract
#print axioms xy_coeff
#print axioms scalar_arc_iff
#print axioms visible_xy
end AToricScalarArc419
