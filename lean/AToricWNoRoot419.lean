import AToricWTest419
import Mathlib.Algebra.CharP.Two

namespace AToricWNoRoot419
open AToricJetSpecialize419 AToricSymTests419 AToricWTest419
universe u
variable (k : Type u) [Field k] [CharP k 2]
local notation "J" => AToricSymTests419.J p k
local notation "τ" => t k p.n

/-- The tested z unit is not a square, even in the finite jet ring. -/
theorem non_square : ¬ ∃ a : J, a^2=1+τ := by
  rintro ⟨a,ha⟩
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective a
  change jetMk k p.n f=a at hf
  rw [← hf,← map_pow] at ha
  let i : Fin p.n := ⟨1,by decide⟩
  have hc := congrArg (fun q : J => AToricJetSpecialize419.coeff k p.n q i) ha
  change AToricJetSpecialize419.coeff k p.n (jetMk k p.n (f^2)) i =
    AToricJetSpecialize419.coeff k p.n (1+τ) i at hc
  conv_rhs at hc => rw [show (1:J)+τ=τ^0+τ^1 by rw [pow_zero,pow_one]]
  rw [coeff_add,coeff_tpow,coeff_tpow,if_neg (by decide : ¬(0:ℕ)=i.val),if_pos rfl,zero_add,
    AToricJetSpecialize419.coeff_mk] at hc
  have hanti : Finset.antidiagonal (1:ℕ)={(0,1),(1,0)} := by decide
  have hf' : (f^2).coeff 1 = (2:k) * (f.coeff 0*f.coeff 1) := by
    rw [pow_two,Polynomial.coeff_mul,hanti,Finset.sum_insert,Finset.sum_singleton]
    · ring
    · decide
  change (f^2).coeff 1=1 at hc
  rw [hf',CharTwo.two_eq_zero,zero_mul] at hc
  exact zero_ne_one hc

theorem non_fourth_power : ¬ ∃ a : J, a^4=1+τ := by
  rintro ⟨a,h⟩
  exact non_square k ⟨a^2,by simpa only [← pow_mul] using h⟩

#print axioms non_square
#print axioms non_fourth_power
end AToricWNoRoot419
