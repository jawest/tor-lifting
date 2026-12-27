import AToricSymDepth419
import Mathlib.Algebra.GeomSum

namespace AToricMixedArc419
open PowerSeries AToricSymTests419 AToricSymFormalArc419
universe u
variable (k : Type u) [Field k] (p : Bounds)
local notation "T" => (X : PowerSeries k)

private theorem factor (u x : PowerSeries k) (h : T^p.n ∣ x-T^p.b*u) :
    ∃ w : PowerSeries k, x=T^p.b*(u+T^p.e*w) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,?_⟩
  change x-T^p.b*u=T^(p.b+p.e)*w at hw
  rw [pow_add] at hw
  linear_combination hw

private theorem zfactor (z : PowerSeries k) (h : T^p.n ∣ z-T^p.q) :
    ∃ v : PowerSeries k, z^p.m=T^(2*p.b)*(1+T^p.e*v) := by
  obtain ⟨w,hw⟩ := h
  have hq : p.q≤p.a := by
    unfold Bounds.a
    simpa using Nat.mul_le_mul_left p.q p.hj
  have hn : p.q≤p.n := (q_lt p).le
  have he : p.e≤p.n-p.q := by unfold Bounds.n Bounds.b; omega
  have hn' : (T)^p.n=T^p.q*T^(p.n-p.q) := by
    rw [← pow_add,Nat.add_sub_of_le hn]
  have hz : z=T^p.q*(1+T^(p.n-p.q)*w) := by rw [hn'] at hw; linear_combination hw
  have hd : (T)^p.e ∣ (1+T^(p.n-p.q)*w)-1 := by
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow T he) _
  obtain ⟨v,hv⟩ := hd.trans (sub_dvd_pow_sub_pow (1+T^(p.n-p.q)*w) 1 p.m)
  rw [one_pow] at hv
  refine ⟨v,?_⟩
  rw [hz,mul_pow,←pow_mul,q_times_m]
  linear_combination T^(2*p.b)*hv

/-- Finite solution with the perturbed y-coordinate fixed to the given jet. -/
def finitePerturbed (L : ℕ) : Prop :=
  ∃ x y z : PowerSeries k, T^p.n ∣ x-T^p.b ∧
    T^p.n ∣ y-T^p.b*(1+T) ∧ T^p.n ∣ z-T^p.q ∧ T^L ∣ x*y-z^p.m

theorem perturbation_coefficient (he : 1<p.e) (x y z : PowerSeries k)
    (hx : T^p.n ∣ x-T^p.b)
    (hy : T^p.n ∣ y-T^p.b*(1+T)) (hz : T^p.n ∣ z-T^p.q) :
    coeff k (2*p.b+1) (x*y-z^p.m)=1 := by
  have hx' : T^p.n ∣ x-T^p.b*1 := by simpa only [mul_one] using hx
  obtain ⟨u,hu⟩ := factor k p 1 x hx'
  obtain ⟨v,hv⟩ := factor k p (1+T) y hy
  obtain ⟨w,hw⟩ := zfactor k p z hz
  have e : x*y-z^p.m=T^(2*p.b)*(T+T^p.e*(v+u*(1+T)+T^p.e*u*v-w)) := by
    rw [hu,hv,hw,two_mul,pow_add]
    ring
  rw [e,coeff_X_pow_mul',if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rw [map_add,coeff_X_pow_mul',if_neg (Nat.not_le_of_gt he),add_zero,coeff_X]
  simp

theorem finitePerturbed_iff (he : 1<p.e) (L : ℕ) :
    finitePerturbed k p L ↔ L≤2*p.b+1 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,⟨w,hw⟩⟩
    by_contra h
    have hc := perturbation_coefficient k p he x y z hx hy hz
    rw [hw,coeff_X_pow_mul',if_neg h] at hc
    exact zero_ne_one hc
  · intro h
    refine ⟨T^p.b,T^p.b*(1+T),T^p.q,?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · have hx : T^p.b*(T^p.b*(1+T))-(T^p.q)^p.m=T^(2*p.b+1) := by
        rw [← pow_mul,q_times_m,pow_add,pow_one,two_mul,pow_add]
        ring
      rw [hx]
      exact pow_dvd_pow _ h

theorem not_exact_perturbed (he : 1<p.e) :
    ¬ ∃ x y z : PowerSeries k, T^p.n ∣ x-T^p.b ∧
      T^p.n ∣ y-T^p.b*(1+T) ∧ T^p.n ∣ z-T^p.q ∧ x*y=z^p.m := by
  rintro ⟨x,y,z,hx,hy,hz,h⟩
  have hc := perturbation_coefficient k p he x y z hx hy hz
  rw [h,sub_self,map_zero] at hc
  exact zero_ne_one hc

#print axioms perturbation_coefficient
#print axioms finitePerturbed_iff
#print axioms not_exact_perturbed
end AToricMixedArc419
