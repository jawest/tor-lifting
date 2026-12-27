import AToricPlateauRing419
import OddThreshold419

noncomputable section
namespace OddSeries419
open OddCentral419 OddThreshold419 AToricPlateauRing419
open AToricJetSpecialize419 (D t t_power_zero)
set_option maxHeartbeats 600000
variable (k : Type) [Field k] {N i s c u b d : ℕ}
local notation "τ" => t k N
local notation "J" => D k N

structure Bounds (i s c u b d N : ℕ) : Prop where
  pos : 1 ≤ i
  center : s = i*c
  balance : u+b = (2*i+1)*c
  lo : s < u
  ord : u ≤ b
  hi : b < d
  vis : d < N
  late : N+s ≤ u+d

variable (q : Bounds i s c u b d N)
theorem Bounds.arith (w : Bounds i s c u b d N) :
    u+b = 2*s+c ∧ c ≤ s := by
  rw [w.balance,w.center,add_mul,one_mul,mul_assoc]
  exact ⟨rfl,by simpa using Nat.mul_le_mul_right c w.pos⟩

theorem zero_pow (N n : ℕ) : (t k N)^n=0 ↔ N ≤ n := by
  refine ⟨fun h => (dvd_pow_iff k N N n le_rfl).mp ?_,t_power_zero k⟩
  rw [h]
  exact dvd_zero _

include q in
theorem residual (j : ℕ) (hj : j ≤ s) :
    τ^(2*s+c-2*j)-τ^(u-j)*τ^(b-j)=0 ∧
    τ^(2*s+c-2*j)-τ^(u-j)*(τ^(b-j)+τ^(d-j)) = -τ^(u+d-2*j) := by
  have := q.arith.1
  have := q.lo
  have := q.ord
  have := q.hi
  rw [mul_add,←pow_add,←pow_add,show u-j+(b-j)=2*s+c-2*j by omega,
    show u-j+(d-j)=u+d-2*j by omega]
  exact ⟨sub_self _,by ring⟩

include q in
theorem goodPlateau : (τ^c)^i * (τ^c - τ^(u-s)*τ^(b-s))=0 := by
  rw [←pow_add,show u-s+(b-s)=c by have := q.lo; have := q.ord; have := q.arith.1; omega,
    sub_self,mul_zero]

include q in
theorem badPlateau : (τ^c)^i * (τ^c - τ^(u-s)*(τ^(b-s)+τ^(d-s)))=0 := by
  have := q.lo
  have := q.ord
  have := q.hi
  have := q.late
  have := q.arith.1
  rw [←pow_mul,mul_comm c i,←q.center,mul_add,←pow_add,←pow_add,
    show u-s+(b-s)=c by omega,sub_add_eq_sub_sub,sub_self,zero_sub,mul_neg (τ^s) (τ^(u-s+(d-s))),←pow_add,
    (zero_pow k N _).mpr (by omega),neg_zero]

include q in
theorem kills_test {Y : J} (hY : τ^(u-s) ∣ Y) (n : ℕ) :
    checkedKills ((τ^c)^i) (τ^(u-s)) Y (τ^c) (τ^n) ↔
    τ^n * (τ^c - τ^(u-s)*Y)=0 ∧ 2*s-u ≤ n := by
  have := q.lo
  have := q.ord
  have := q.hi
  have := q.vis
  rw [←pow_mul,mul_comm c i,←q.center,
    four_conditions _ _ _ _ _ (τ^(N-s)) (ann k N s (by omega)),←pow_add,
    dvd_pow_iff k N s _ (by omega)]
  constructor
  · exact fun h => ⟨h.1,by have := h.2.2.1;omega⟩
  · rintro ⟨h,h'⟩
    refine ⟨h,?_,by omega,?_⟩
    · obtain ⟨r,rfl⟩ := hY
      rw [←mul_assoc,mul_right_comm _ r,←pow_add,←pow_add,t_power_zero k (by omega),zero_mul]
    · rw [←pow_add,dvd_pow_iff k N s _ (by omega)]
      omega

include q in
theorem thresholds (n : ℕ) :
    (checkedKills ((τ^c)^i) (τ^(u-s)) (τ^(b-s)) (τ^c) (τ^n) ↔ 2*s-u ≤ n) ∧
    (checkedKills ((τ^c)^i) (τ^(u-s)) (τ^(b-s)+τ^(d-s)) (τ^c) (τ^n) ↔
      2*s-u+(N-d) ≤ n) := by
  have := q.lo
  have := q.ord
  have := q.hi
  have := q.vis
  have := q.arith
  have h : τ^(u-s) ∣ τ^(b-s) := pow_dvd_pow _ (by omega)
  rw [kills_test k q h,kills_test k q (dvd_add h (pow_dvd_pow _ (by omega))),
    mul_add,←pow_add,←pow_add,show u-s+(b-s)=c by omega,sub_self,mul_zero,
    sub_add_eq_sub_sub,sub_self,zero_sub,mul_neg (τ^n) (τ^(u-s+(d-s))),←pow_add,neg_eq_zero,zero_pow]
  exact ⟨by simp,by omega⟩

end OddSeries419
