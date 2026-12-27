import AsymProfile419
import Mathlib.Algebra.GeomSum
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

variable {s : R} {b₁ b₂ q e m N : ℕ}

/-- Factoring after changing a representative by a multiple of s^N. -/
theorem factor {n : ℕ} {x U : R} (h : s^N ∣ x-s^n*U) (hn : n+e≤N) :
    ∃ a, x=s^n*(U+s^e*a) := by
  obtain ⟨a,ha⟩ := dvd_trans (pow_dvd_pow s hn) h
  rw [pow_add] at ha
  exact ⟨a,by linear_combination ha⟩

theorem stable {x y z U V W : R} (bal : b₁+b₂=q*m)
    (hx : s^N ∣ x-s^b₁*U) (hy : s^N ∣ y-s^b₂*V) (hz : s^N ∣ z-s^q*W)
    (h₁ : b₁+e≤N) (h₂ : b₂+e≤N) (h₃ : q+e≤N) :
    ∃ a, z^m-x*y=s^(b₁+b₂)*(W^m-U*V+s^e*a) := by
  obtain ⟨a,rfl⟩ := factor hx h₁
  obtain ⟨b,rfl⟩ := factor hy h₂
  obtain ⟨c,rfl⟩ := factor hz h₃
  have hd : s^e ∣ (W+s^e*c)-W := by rw [add_sub_cancel_left];exact dvd_mul_right _ _
  obtain ⟨d,hd⟩ := hd.trans (sub_dvd_pow_sub_pow (W+s^e*c) W m)
  refine ⟨d-a*V-b*U-s^e*a*b,?_⟩
  rw [mul_pow,←pow_mul,←bal,pow_add]
  linear_combination s^b₁*s^b₂*hd

variable [IsDomain R]

theorem stable_iff {x y z U V W : R} (bal : b₁+b₂=q*m)
    (hx : s^N ∣ x-s^b₁*U) (hy : s^N ∣ y-s^b₂*V) (hz : s^N ∣ z-s^q*W)
    (h₁ : b₁+e≤N) (h₂ : b₂+e≤N) (h₃ : q+e≤N) (ns : s≠0) :
    s^(b₁+b₂+e) ∣ z^m-x*y ↔ s^e ∣ W^m-U*V := by
  obtain ⟨a,ha⟩ := stable bal hx hy hz h₁ h₂ h₃
  rw [ha,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ ns)]
  exact dvd_add_left (dvd_mul_right _ _)

def liftable (s U V W : R) (b₁ b₂ q m N : ℕ) :=
  ∃ x y z : R, s^N ∣ x-s^b₁*U ∧ s^N ∣ y-s^b₂*V ∧ s^N ∣ z-s^q*W ∧ x*y=z^m

theorem liftable_iff {U V W : R} (bal : b₁+b₂=q*m) (em : max b₁ b₂ + e=N)
    (qm : q≤max b₁ b₂) (ns : s≠0) (units : s^e ∣ W^m-U*V → IsUnit U ∧ IsUnit V) :
    liftable s U V W b₁ b₂ q m N ↔ s^e ∣ W^m-U*V := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    apply (stable_iff bal hx hy hz (by omega) (by omega) (by omega) ns).mp
    rw [h,sub_self];exact dvd_zero _
  · intro h
    obtain ⟨u,hu⟩ := (units h).1
    obtain ⟨v,hv⟩ := (units h).2
    obtain ⟨a,ha⟩ := h
    have e₁ : U*↑u⁻¹=1 := by rw [←hu];exact Units.mul_inv _
    have e₂ : V*↑v⁻¹=1 := by rw [←hv];exact Units.mul_inv _
    by_cases he : b₁≤b₂
    · refine ⟨s^b₁*U,s^b₂*(V+s^e*a*↑u⁻¹),s^q*W,by simp,?_,by simp,?_⟩
      · refine ⟨a*↑u⁻¹,?_⟩
        rw [show N=b₂+e by omega,pow_add];ring
      · rw [mul_pow,←pow_mul,←bal,pow_add]
        linear_combination -s^b₁*s^b₂*ha+s^b₁*s^b₂*s^e*a*e₁
    · refine ⟨s^b₁*(U+s^e*a*↑v⁻¹),s^b₂*V,s^q*W,?_,by simp,by simp,?_⟩
      · refine ⟨a*↑v⁻¹,?_⟩
        rw [show N=b₁+e by omega,pow_add];ring
      · rw [mul_pow,←pow_mul,←bal,pow_add]
        linear_combination -s^b₁*s^b₂*ha+s^b₁*s^b₂*s^e*a*e₂

end Asym419
