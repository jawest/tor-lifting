import AsymVal419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

variable {a b r u : ℕ} {x y A B C X Y : AToricJetSpecialize419.D k N}

theorem strict_dvd (ob : ordEq B (τ^b)) (hr : r < b) (d : J) :
    B*d ∣ τ^r*d ↔ τ^r*d=0 := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨w,hw⟩ := (ob B).mp (dvd_refl B)
    let n := τ^(b-r)*w*p
    have hn : IsNilpotent n := by
      refine ⟨N,?_⟩
      unfold n
      rw [mul_pow,mul_pow,←pow_mul,t_power_zero k (show N ≤ (b-r)*N from
        Nat.le_mul_of_pos_left N (by omega)),zero_mul,zero_mul]
    have he : B = τ^r*τ^(b-r)*w := by rw [←pow_add,Nat.add_sub_of_le hr.le,hw]
    have hz : (1-n)*(τ^r*d)=0 := by
      unfold n
      rw [he] at hp
      linear_combination hp
    exact hn.isUnit_one_sub.mul_right_eq_zero.mp hz
  · intro h
    rw [h]
    exact dvd_zero _

theorem scaled (hx : x=B*X) (hy : y=A*Y) (ax : A ∣ x) (by' : B ∣ y)
    (oa : ordEq A (τ^a)) (ob : ordEq B (τ^b))
    (nu : u ≤ N) (au : a ≤ u) (bu : b ≤ u) (hr : r+u=a+b)
    (dx : τ^(u-b) ∣ X) (dy : τ^(u-a) ∣ Y)
    (full : A*(C-X*Y)=0) (i : ℕ) :
    ArrKill x y A B C (τ^(r+i)) ↔ (B*(C-X*Y)) ∣ τ^(r+i)*(C-X*Y) := by
  apply arrow hx hy ax by' full
  · rw [oa]
    obtain ⟨p,hp⟩ := dx
    rw [hp,←mul_assoc,←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  · rw [ob]
    obtain ⟨p,hp⟩ := dy
    rw [hp,←mul_assoc,←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  · intro v hv
    rw [oa]
    obtain ⟨p,hp⟩ := (polar k N ob (by omega) _).mp hv
    rw [hp,←mul_assoc,←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem criterion (hx : x=B*X) (hy : y=A*Y) (ax : A ∣ x) (by' : B ∣ y)
    (oa : ordEq A (τ^a)) (ob : ordEq B (τ^b))
    (nu : u ≤ N) (au : a ≤ u) (bu : b ≤ u) (hr : r+u=a+b)
    (dx : τ^(u-b) ∣ X) (dy : τ^(u-a) ∣ Y) (bp : 0<b)
    (strict : a<u) :
    (¬EndKill x y (C*A) B (τ^(b-1))) ∧ ArrKill x y A B C (τ^r) ↔
      τ^r*(C-X*Y)=0 := by
  rw [(end_tests (C:=C) k N hx hy ax by' oa ob (by omega) (by omega) (b-1)).1,
      cutoff k N _ b bp (by omega)]
  constructor
  · rintro ⟨full,kill⟩
    exact (strict_dvd k N ob (show r<b by omega) _).mp
      ((scaled k N hx hy ax by' oa ob nu au bu hr dx dy full 0).mp kill)
  · intro hz
    have h : A*(C-X*Y)=0 := by
      obtain ⟨w,hw⟩ := (dvd_trans (pow_dvd_pow τ (show r≤a by omega))
        ((oa A).mp (dvd_refl _)))
      rw [hw,mul_comm _ w,mul_assoc,hz,mul_zero]
    exact ⟨h,(scaled k N hx hy ax by' oa ob nu au bu hr dx dy h 0).mpr
      (by rw [Nat.add_zero,hz];exact dvd_zero _)⟩
end Asym419
