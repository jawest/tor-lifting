import AsymStrict419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

variable {a b r u d : ℕ} {x y A B C X Y : AToricJetSpecialize419.D k N}

theorem mult_ord {p q : J} {i j : ℕ} (hp : ordEq p (τ^i)) (hq : ordEq q (τ^j)) :
    ordEq (p*q) (τ^(i+j)) := by
  rw [pow_add]
  intro v
  exact ⟨dvd_trans (mul_dvd_mul ((hp _).mp (dvd_refl _)) ((hq _).mp (dvd_refl _))),
    dvd_trans (mul_dvd_mul ((hp _).mpr (dvd_refl _)) ((hq _).mpr (dvd_refl _)))⟩

theorem pow_dvd (i j : ℕ) : τ^i ∣ τ^j ↔ min N i ≤ j := by
  by_cases h : i ≤ N
  · rw [min_eq_right h,dvd_pow_iff k N _ _ h]
  · rw [min_eq_left (le_of_not_ge h),t_power_zero k (show N ≤ i by omega),←t_nil k N,
      dvd_pow_iff k N N j le_rfl]

theorem divides {p q : J} {i j : ℕ} (hp : ordEq p (τ^i)) (hq : ordEq q (τ^j)) :
    p ∣ q ↔ min N i ≤ j := by
  rw [←pow_dvd k N i j,hp]
  exact ⟨fun h => dvd_trans h ((hq _).mpr (dvd_refl _)),
    fun h => dvd_trans h ((hq _).mp (dvd_refl _))⟩

/-- h is the defect order before capping, or a sufficiently high representative. -/
theorem profile (hx : x=B*X) (hy : y=A*Y)
    (oa : ordEq A (τ^a)) (ob : ordEq B (τ^b)) (od : ordEq (C-X*Y) (τ^d))
    (nu : u ≤ N) (au : a ≤ u) (bu : b ≤ u) (hr : r+u=a+b)
    (dx : τ^(u-b) ∣ X) (dy : τ^(u-a) ∣ Y)
    (h : ℕ) (eh : h=a+b+d) :
    (∀ l, EndKill x y (C*A) B (τ^l) ↔ b≤l ∨ h≤N+l) ∧
    (∀ l, EndKill x y A (C*B) (τ^l) ↔ a≤l ∨ h≤N+l) ∧
    (N+b ≤ h → ∀ i, ArrKill x y A B C (τ^(r+i)) ↔ N+u≤h+i ∨ u≤a+i) := by
  have ax : A ∣ x := by
    rw [oa,hx]
    apply dvd_trans (pow_dvd_pow τ au)
    simpa only [←pow_add,Nat.add_sub_of_le bu] using mul_dvd_mul ((ob B).mp (dvd_refl _)) dx
  have by' : B ∣ y := by
    rw [ob,hy]
    apply dvd_trans (pow_dvd_pow τ bu)
    simpa only [←pow_add,Nat.add_sub_of_le au] using mul_dvd_mul ((oa A).mp (dvd_refl _)) dy
  have es := end_tests (C:=C) k N hx hy ax by' oa ob (by omega) (by omega)
  have s := mult_ord k N oa od
  have t' := mult_ord k N ob od
  refine ⟨fun l => ?_,fun l => ?_,fun full i => ?_⟩
  · rw [(es l).1,s,pow_dvd];omega
  · rw [(es l).2,t',pow_dvd];omega
  · have hf : A*(C-X*Y)=0 := by
      have he := (s _).mp (dvd_refl _)
      rw [t_power_zero k (show N ≤ a+d by omega),zero_dvd_iff] at he
      exact he
    have tr : ordEq (τ^(r+i)) (τ^(r+i)) := fun _ => Iff.rfl
    rw [scaled k N hx hy ax by' oa ob nu au bu hr dx dy hf,
      divides k N t' (mult_ord k N tr od)]
    omega

end Asym419
