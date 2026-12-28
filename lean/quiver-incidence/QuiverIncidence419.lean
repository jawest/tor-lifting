import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Basic

/-!
The normalized coordinate part of the quiver cutoff. The paper separately
normalizes the moving frame, removes representative units, and uses the DVR
valuation. No finite-field enumeration is used in these proofs.
-/

namespace QuiverLifting

/-- In a primitive affine normalization these are the four line constants and
the coordinates of the three successively constructed points. -/
structure Round (A : Type*) where
  diagonal : A
  transferred : A
  horizontal : A
  slope : A
  vertical : A
  outX : A
  outY : A

variable {A : Type*} [CommRing A]

/-- The selected products after substituting normalized coordinates. -/
def Valid (x : A) (r : Round A) : Prop :=
  x - r.diagonal = 0 ∧
  r.transferred - r.diagonal = 0 ∧
  r.transferred - r.horizontal = 0 ∧
  r.horizontal - r.slope = 0 ∧
  x - r.vertical = 0 ∧
  r.outX - r.vertical = 0 ∧
  r.outY - r.slope * r.outX = 0

def canonical (x : A) : Round A where
  diagonal := x
  transferred := x
  horizontal := x
  slope := x
  vertical := x
  outX := x
  outY := x * x

theorem valid_iff (x : A) (r : Round A) : Valid x r ↔ r = canonical x := by
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    rcases r with ⟨d,y,h,l,v,u,w⟩
    dsimp at h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hd : d = x := (sub_eq_zero.mp h₁).symm
    have hy : y = x := (sub_eq_zero.mp h₂).trans hd
    have hh : h = x := (sub_eq_zero.mp h₃).symm.trans hy
    have hl : l = x := (sub_eq_zero.mp h₄).symm.trans hh
    have hv : v = x := (sub_eq_zero.mp h₅).symm
    have hu : u = x := (sub_eq_zero.mp h₆).trans hv
    have hw : w = x * x := by
      calc
        w = l * u := sub_eq_zero.mp h₇
        _ = x * x := by rw [hl, hu]
    simp [canonical, hd, hy, hh, hl, hv, hu, hw]
  · rintro rfl
    simp [Valid, canonical]

/-- The optional horizontal projection leaves the output coordinate unchanged
when the names of the axes are exchanged. -/
theorem carry_iff (r : Round A) (y : A) :
    (∃ h : A, r.outY - h = 0 ∧ y - h = 0) ↔ y = r.outY := by
  constructor
  · rintro ⟨h,h₁,h₂⟩
    exact (sub_eq_zero.mp h₂).trans (sub_eq_zero.mp h₁).symm
  · rintro rfl
    exact ⟨r.outY, sub_self _, sub_self _⟩

/-- After axis exchange each nonfinal round feeds the same scalar circuit. -/
def Closes : Nat → A → Prop
  | 0, x => x = 0
  | s + 1, x => ∃ r : Round A, Valid x r ∧ Closes s r.outY

theorem closes_iff_pow (s : Nat) (x : A) : Closes s x ↔ x ^ (2 ^ s) = 0 := by
  induction s generalizing x with
  | zero => simp [Closes]
  | succ s ih =>
    change (∃ r : Round A, Valid x r ∧ Closes s r.outY) ↔ x ^ (2 ^ (s + 1)) = 0
    have hpow : (x * x) ^ (2 ^ s) = x ^ (2 ^ (s + 1)) := by
      rw [← pow_two, ← pow_mul, pow_succ']
    constructor
    · rintro ⟨r,hr,h⟩
      have he := (valid_iff x r).mp hr
      subst r
      exact hpow ▸ (ih (x * x)).mp h
    · intro h
      refine ⟨canonical x, (valid_iff x (canonical x)).mpr rfl, ?_⟩
      exact (ih (x * x)).mpr (hpow.symm ▸ h)

/-- Cramer's identities used in the unit-minor normalization argument. -/
theorem pivot_identities (a b c d e f x y z : A)
    (h₁ : a*x + b*y + c*z = 0) (h₂ : d*x + e*y + f*z = 0) :
    (a*e-b*d)*x = (b*f-c*e)*z ∧ (a*e-b*d)*y = (c*d-a*f)*z := by
  constructor
  · calc
      (a*e-b*d)*x = (b*f-c*e)*z + (e*(a*x + b*y + c*z) - b*(d*x + e*y + f*z)) := by ring
      _ = (b*f-c*e)*z := by simp [h₁,h₂]
  · calc
      (a*e-b*d)*y = (c*d-a*f)*z + (a*(d*x + e*y + f*z) - d*(a*x + b*y + c*z)) := by ring
      _ = (c*d-a*f)*z := by simp [h₁,h₂]


theorem pivot_unique (a b c d e f x y x' y' z : A) (hunit : IsUnit (a*e-b*d))
    (h₁ : a*x + b*y + c*z = 0) (h₂ : d*x + e*y + f*z = 0)
    (h₁' : a*x' + b*y' + c*z = 0) (h₂' : d*x' + e*y' + f*z = 0) :
    x = x' ∧ y = y' := by
  have h := pivot_identities a b c d e f x y z h₁ h₂
  have h' := pivot_identities a b c d e f x' y' z h₁' h₂'
  exact ⟨hunit.mul_left_cancel (h.1.trans h'.1.symm),
    hunit.mul_left_cancel (h.2.trans h'.2.symm)⟩

theorem cross_product_incides (a b c d e f : A) :
    a*(b*f-c*e) + b*(c*d-a*f) + c*(a*e-b*d) = 0 ∧
    d*(b*f-c*e) + e*(c*d-a*f) + f*(a*e-b*d) = 0 := by
  constructor <;> ring

theorem power_of_principal_factor (t u : A) (a s : Nat) :
    (t ^ a * u) ^ (2 ^ s) = t ^ (a * 2 ^ s) * u ^ (2 ^ s) := by
  rw [mul_pow, pow_mul]

#print axioms pivot_unique
#print axioms cross_product_incides
#print axioms power_of_principal_factor

#print axioms valid_iff
#print axioms carry_iff
#print axioms closes_iff_pow
#print axioms pivot_identities

end QuiverLifting
