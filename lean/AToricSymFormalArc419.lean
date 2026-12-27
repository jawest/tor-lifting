import AToricSymTests419
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

namespace AToricSymFormalArc419
open PowerSeries AToricSymTests419
universe u
variable (k : Type u) [Field k] (p : Bounds)

def formalArc (c : k) : Prop :=
  ∃ x y z : PowerSeries k, (X : PowerSeries k)^p.n ∣ x-C k c*X^p.b ∧
    (X : PowerSeries k)^p.n ∣ y-C k c*X^p.b ∧
    (X : PowerSeries k)^p.n ∣ z-X^p.q ∧ x*y=z^p.m

theorem unit_arc : formalArc k p 1 := by
  use X^p.b,X^p.b,X^p.q
  simp [← pow_add,← pow_mul,q_times_m, two_mul]

theorem leading_power (z : PowerSeries k) (hz : (X : PowerSeries k)^p.n ∣ z-X^p.q) :
    coeff k (2*p.b) (z^p.m) = 1 := by
  obtain ⟨w,hw⟩ := hz
  have hq := q_lt p
  have ePow : (X : PowerSeries k)^p.n = X^p.q*X^(p.n-p.q) := by
    rw [← pow_add,Nat.add_sub_of_le hq.le]
  have ez : z = X^p.q*(1+X^(p.n-p.q)*w) := by
    rw [ePow] at hw
    linear_combination hw
  rw [ez,mul_pow,← pow_mul,q_times_m,coeff_X_pow_mul']
  simp only [le_refl,if_true,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_pow,map_add,
    map_one,map_mul,constantCoeff_X]
  have hne : p.n-p.q≠0 := by omega
  simp [zero_pow hne]

theorem zero_nonarc : ¬ formalArc k p 0 := by
  unfold formalArc
  simp only [map_zero,zero_mul,sub_zero]
  rintro ⟨x,y,z,⟨a,ha⟩,⟨b,hb⟩,hz,h⟩
  have he0 : coeff k (2*p.b) (x*y) = 0 := by
    have e : x*y = X^(p.n+p.n)*(a*b) := by rw [ha,hb,pow_add]; ring
    rw [e,coeff_X_pow_mul',if_neg]
    have e := b_lt p
    omega
  rw [h,leading_power k p z hz] at he0
  exact (one_ne_zero : (1 : k) ≠ 0) he0

#print axioms unit_arc
#print axioms leading_power
#print axioms zero_nonarc
end AToricSymFormalArc419
