import AsymCutoff419
import AsymChecks419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem last (k : Type) [Field k] (U : Polynomial k) (a b N : ℕ)
    (hb : 0<b) (hi : max a b < N) (hu : U.coeff 0≠1) (M : ℕ) :
    reaches Polynomial.X 1 U 1 a b 1 (a+b) N M ↔ M≤a+b := by
  let s := (Polynomial.X : Polynomial k)
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    by_contra hM
    have hv := (stable_iff (m:=a+b) (by simp : a+b=1*(a+b))
      hx hy hz (show a+1≤N by omega) (by omega) (by omega) Polynomial.X_ne_zero).mp
        (dvd_trans (pow_dvd_pow s (by omega)) h)
    have he := Polynomial.X_pow_dvd_iff.mp hv 0 (by decide)
    apply hu
    symm
    apply sub_eq_zero.mp
    simpa [Polynomial.coeff_sub] using he
  · intro h
    refine ⟨s^a*1,s^b*U,s^1*1,by simp [s],by simp [s],by simp [s],?_⟩
    apply dvd_trans (pow_dvd_pow s h)
    refine ⟨1-U,?_⟩
    rw [pow_one,mul_one,pow_add]
    ring

theorem verified_last (M : ℕ) :
    (reaches (Polynomial.X : Polynomial (ZMod 2)) 1 0 1 2 2 1 4 3 M ↔ M≤4) ∧
    (reaches (Polynomial.X : Polynomial (ZMod 5)) 1 2 1 2 3 1 5 4 M ↔ M≤5) ∧
    (reaches (Polynomial.X : Polynomial (ZMod 5)) 1 2 1 3 3 1 6 5 M ↔ M≤6) := by
  have h : (2:Polynomial (ZMod 5)).coeff 0 ≠ 1 := by
    rw [show (2:Polynomial (ZMod 5))=1+1 by ring,Polynomial.coeff_add,Polynomial.coeff_one]
    norm_num
    decide
  exact ⟨last (ZMod 2) 0 2 2 3 (by decide) (by decide) (by simp) M,
    last (ZMod 5) 2 2 3 4 (by decide) (by decide) h M,
    last (ZMod 5) 2 3 3 5 (by decide) (by decide) h M⟩
end Asym419
