import AsymLift419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

variable [IsDomain R] {s : R} (ρ : R →+* D k N)
    (hs : ρ s=t k N) (ker : ∀ a, ρ a=0 ↔ s^N ∣ a)

include hs ker in
theorem trunc_test {d : R} {w : ℕ} (ns : s≠0) (hw : ordEq (ρ d) (τ^w)) (n : ℕ) (hn : n≤N) :
    s^n ∣ d ↔ n≤w := by
  constructor
  · intro h
    have e := map_dvd ρ h
    rw [map_pow,hs] at e
    exact (dvd_pow_iff k N n w hn).mp (dvd_trans e ((hw _).mpr (dvd_refl _)))
  · intro h
    have e := dvd_trans (pow_dvd_pow τ h) ((hw _).mp (dvd_refl _))
    obtain ⟨a,ha⟩ := e
    have hz : ρ (s^(N-n)*d)=0 := by
      rw [map_mul,map_pow,hs,ha,←mul_assoc,←pow_add,Nat.sub_add_cancel hn,t_nil,zero_mul]
    have hd := (ker _).mp hz
    rw [show s^N=s^(N-n)*s^n by rw [←pow_add,Nat.sub_add_cancel hn]] at hd
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ ns)).mp hd

def reaches (s U V W : R) (b₁ b₂ q m N M : ℕ) :=
  ∃ x y z : R, s^N ∣ x-s^b₁*U ∧ s^N ∣ y-s^b₂*V ∧ s^N ∣ z-s^q*W ∧ s^M ∣ z^m-x*y

variable {b₁ b₂ q m w u h : ℕ} {U V W : R}
include hs ker in
theorem exact_precision (bal : b₁+b₂=q*m) (hi : max b₁ b₂<N) (lo : u=min b₁ b₂)
    (qm : q≤max b₁ b₂) (ns : s≠0)
    (units : s^(N-max b₁ b₂) ∣ W^m-U*V → IsUnit U ∧ IsUnit V)
    (dw : ordEq (ρ (W^m-U*V)) (τ^w)) (eh : h=b₁+b₂+w) :
    (liftable s U V W b₁ b₂ q m N ↔ N+u≤h) ∧
    (∀ M, reaches s U V W b₁ b₂ q m N M ↔ N+u≤h ∨ M≤h) := by
  have arc := (liftable_iff bal (Nat.add_sub_of_le hi.le) qm ns units).trans
    (trunc_test k N ρ hs ker ns dw _ (Nat.sub_le _ _))
  have e : liftable s U V W b₁ b₂ q m N ↔ N+u≤h := arc.trans (by omega)
  refine ⟨e,fun M => ?_⟩
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,he⟩
    by_cases big : M≤b₁+b₂
    · omega
    let n := min (M-(b₁+b₂)) (N-max b₁ b₂)
    have ht := (stable_iff bal hx hy hz (by unfold n;omega : b₁+n≤N)
      (by unfold n;omega) (by unfold n;omega) ns).mp
      (dvd_trans (pow_dvd_pow s (by unfold n;omega)) he)
    have hw := (trunc_test k N ρ hs ker ns dw n (by unfold n;omega)).mp ht
    unfold n at hw
    omega
  · rintro (a|a)
    · obtain ⟨x,y,z,hx,hy,hz,he⟩ := e.mpr a
      exact ⟨x,y,z,hx,hy,hz,by rw [he,sub_self];exact dvd_zero _⟩
    · by_cases yes : N+u≤h
      · obtain ⟨x,y,z,hx,hy,hz,he⟩ := e.mpr yes
        exact ⟨x,y,z,hx,hy,hz,by rw [he,sub_self];exact dvd_zero _⟩
      refine ⟨s^b₁*U,s^b₂*V,s^q*W,by simp,by simp,by simp,?_⟩
      have eq : (s^q*W)^m-s^b₁*U*(s^b₂*V)=s^(b₁+b₂)*(W^m-U*V) := by
        rw [mul_pow,←pow_mul,←bal,pow_add];ring
      rw [eq]
      by_cases low : M≤b₁+b₂
      · exact dvd_mul_of_dvd_left (pow_dvd_pow s low) _
      by_cases small : M-(b₁+b₂) ≤ N-max b₁ b₂
      · have hd := (trunc_test k N ρ hs ker ns dw (M-(b₁+b₂)) (by omega)).mpr (by omega)
        have f := mul_dvd_mul (dvd_refl (s^(b₁+b₂))) hd
        rw [←pow_add,Nat.add_sub_of_le (by omega)] at f
        exact f
      · omega

end Asym419
