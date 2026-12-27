import SeriesVal419
noncomputable section
namespace OddSeries419
open OddCentral419 OddThreshold419 AToricPlateauRing419
open AToricJetSpecialize419 (D t t_power_zero)
set_option maxHeartbeats 600000
variable (k : Type) [Field k] {N i s c u b d : ℕ}
local notation "τ" => t k N
local notation "J" => D k N

open Polynomial
variable (q : Bounds i s c u b d N)
local notation "T" => (Polynomial.X : Polynomial k)

theorem unit_pow (x y : Polynomial k) (m : ℕ) :
    ∃ w, (1+x*y)^m=1+x*w := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨w,e⟩ := ih
    exact ⟨y+w+x*w*y,by rw [pow_succ,e]; ring⟩

include q in
theorem lift_exact : T^u*T^b=(T^c)^(2*i+1) := by
  rw [←pow_add,←pow_mul,mul_comm c, q.balance]

include q in
theorem perturb (a w v : Polynomial k) : ∃ e : Polynomial k,
    (T^u+T^N*a)*(T^b+T^d+T^N*w) - (T^c+T^N*v)^(2*i+1) =
      T^(u+d) + T^(u+N)*e := by
  have := q.arith
  have := q.lo
  have := q.ord
  have := q.hi
  have := q.vis
  have eqZ : T^c+T^N*v=T^c*(1+T^(N-c)*v) := by
    rw [mul_add,mul_one,←mul_assoc,←pow_add,show c+(N-c)=N by omega]
  obtain ⟨g,hg⟩ := unit_pow k (T^(N-c)) v (2*i+1)
  rw [eqZ,mul_pow,hg,←lift_exact k q]
  refine ⟨w+T^(b-u)*a+T^(d-u)*a+T^(N-u)*a*w-T^(b-c)*g,?_⟩
  have hb : T^u*T^(b-u)=T^b := by rw [←pow_add,show u+(b-u)=b by omega]
  have hd : T^u*T^(d-u)=T^d := by rw [←pow_add,show u+(d-u)=d by omega]
  have hn : T^u*T^(N-u)=T^N := by rw [←pow_add,show u+(N-u)=N by omega]
  have hz : T^N*T^(b-c)=T^b*T^(N-c) := by
    rw [←pow_add,←pow_add,show N+(b-c)=b+(N-c) by omega]
  rw [pow_add T u d,pow_add T u N]
  linear_combination -(T^N*a)*hb-(T^N*a)*hd-(T^N*a*w)*hn+(T^u*g)*hz

include q in
theorem lift_iff (M : ℕ) :
    (∃ a w v : Polynomial k, T^M ∣
      (T^u+T^N*a)*(T^b+T^d+T^N*w) - (T^c+T^N*v)^(2*i+1)) ↔ M≤u+d := by
  constructor
  · rintro ⟨a,w,v,h⟩
    obtain ⟨e,he⟩ := perturb k q a w v
    rw [he] at h
    by_contra hm
    have ha : T^(u+d+1) ∣ T^(u+d)+T^(u+N)*e := (pow_dvd_pow T (by omega)).trans h
    have hb : T^(u+d+1) ∣ T^(u+N)*e :=
      dvd_mul_of_dvd_left (pow_dvd_pow T (by have := q.vis;omega)) _
    have hd := (dvd_add_left hb).mp ha
    have hcoef := X_pow_dvd_iff.mp hd (u+d) (by omega)
    simp at hcoef
  · intro h
    refine ⟨0,0,0,?_⟩
    simp only [mul_zero,add_zero,←lift_exact k q,mul_add,add_sub_cancel_left,←pow_add]
    exact pow_dvd_pow T h

end OddSeries419
