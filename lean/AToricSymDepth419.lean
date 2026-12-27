import AToricSymFamily419

namespace AToricSymDepth419
open PowerSeries AToricSymTests419 AToricSymFormalArc419
universe u
variable (k : Type u) [Field k] (p : Bounds)

/-- The zero-side jet agrees modulo its given precision with a solution
    to the equation modulo the new precision. -/
def finiteZeroLift (L : ℕ) : Prop :=
  ∃ x y z : PowerSeries k, (X : PowerSeries k)^p.n ∣ x ∧
    (X : PowerSeries k)^p.n ∣ y ∧
    (X : PowerSeries k)^p.n ∣ z-X^p.q ∧ (X : PowerSeries k)^L ∣ x*y-z^p.m

theorem finiteZeroLift_iff (L : ℕ) : finiteZeroLift k p L ↔ L ≤ 2*p.b := by
  constructor
  · rintro ⟨x,y,z,⟨u,hu⟩,⟨v,hv⟩,hz,⟨w,hw⟩⟩
    by_contra hc
    have hm : 2*p.b<L := Nat.lt_of_not_ge hc
    have hxy : coeff k (2*p.b) (x*y) = 0 := by
      have e : x*y = X^(p.n+p.n)*(u*v) := by rw [hu,hv,pow_add]; ring
      rw [e,coeff_X_pow_mul',if_neg]
      have e := b_lt p
      omega
    have hr : coeff k (2*p.b) (x*y-z^p.m)=0 := by
      rw [hw,coeff_X_pow_mul',if_neg (Nat.not_le_of_gt hm)]
    rw [map_sub,hxy,leading_power k p z hz,zero_sub,neg_eq_zero] at hr
    exact one_ne_zero hr
  · intro h
    refine ⟨0,0,X^p.q,dvd_zero _,dvd_zero _,?_,?_⟩
    · rw [sub_self]
      exact dvd_zero _
    · simp only [mul_zero,zero_sub,← pow_mul,q_times_m]
      exact dvd_neg.mpr (pow_dvd_pow _ h)

/-- Every exponent at least three admits a symmetric noncentral pair. -/
theorem bounds_for_exponent (m : ℕ) (hm : 3 ≤ m) (d e : ℕ)
    (hd : 0<d) (he : 0<e) (hed : e≤d) :
    ∃ p : Bounds, p.m=m ∧ p.d=d ∧ p.e=e := by
  let j := (m-1)/2
  let g := m-2*j
  have hj : 0<j := by dsimp [j]; omega
  have hg : 0<g := by dsimp [g,j]; omega
  have hg2 : g≤2*j := by dsimp [g,j]; omega
  have hgd : e≤d*g := by
    exact hed.trans (by simpa using Nat.mul_le_mul_left d (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hg)))
  refine ⟨⟨j,g,d,e,hj,hd,he,hg,hg2,hgd⟩,?_,rfl,rfl⟩
  change 2*j+g=m
  dsimp [g,j]
  omega

#print axioms finiteZeroLift_iff
#print axioms bounds_for_exponent
end AToricSymDepth419
