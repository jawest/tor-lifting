import OddJetOrders419
namespace OddEndpoint419
open OddJetOrders419
universe u
variable (k : Type u) [Field k] (N : ℕ)
local notation "J" => B k N
local notation "τ" => t k N

/-- Annihilation read from the alternating diagonal presentation. -/
def endpointKilled (a b l : ℕ) : Prop :=
  ∀ x y : J, τ^a*x=0 → τ^b*y=0 → (τ^b ∣ τ^l*x) ∧ (τ^a ∣ τ^l*y)

theorem diagonal_exponent (a b l : ℕ) (ha : a≤N) (hb : b≤N) :
    endpointKilled k N a b l ↔ a+b-N≤l := by
  constructor
  · intro h
    have hra : τ^a*τ^(N-a)=0 := by rw [←pow_add,Nat.add_sub_of_le ha,nil]
    have hd := (h (τ^(N-a)) 0 hra (mul_zero _)).1
    rw [←pow_add,pow_dvd_iff k N _ _ hb] at hd
    omega
  · intro h x y hx hy
    obtain ⟨w,hw⟩ := (ann_power k N a ha x).mp hx
    obtain ⟨v,hv⟩ := (ann_power k N b hb y).mp hy
    constructor
    · rw [hw,←mul_assoc,←pow_add]
      exact dvd_mul_of_dvd_left (pow_dvd_pow τ (by omega)) _
    · rw [hv,←mul_assoc,←pow_add]
      exact dvd_mul_of_dvd_left (pow_dvd_pow τ (by omega)) _

theorem determinant_order_exponent (v h l : ℕ) (hv : v≤N) :
    endpointKilled k N v (min N (h-v)) l ↔ min v (h-N)≤l := by
  rw [diagonal_exponent k N _ _ _ hv (min_le_left _ _)]
  by_cases hh : N≤h-v
  · rw [min_eq_left hh,min_eq_left (by omega : v≤h-N)]
    omega
  · rw [min_eq_right (by omega : h-v≤N),min_eq_right (by omega : h-N≤v)]
    omega

#print axioms diagonal_exponent
#print axioms determinant_order_exponent
end OddEndpoint419
