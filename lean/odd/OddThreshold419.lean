import OddCentral419
import Mathlib.Tactic.LinearCombination
namespace OddThreshold419
open OddCentral419
universe u
variable {R : Type u} [CommRing R]

theorem compare_even (p X Y Z : R) : diag 1 Z * below p X Y Z = above p X Y Z * diag Z 1 := by
  mcalc

theorem compare_odd (p X Y Z : R) : diag Z 1 * belowAdj p X Y Z = aboveAdj p X Y Z * diag 1 Z := by
  mcalc

/-- Image annihilation on the diagonalized models. The source cycles are
(u,v) with p*v=0, and the target boundaries are the pairs (0,p*w). -/
def checkedKills (p X Y Z k : R) : Prop :=
  ∀ u v : R, p*v=0 → k*((Z-X*Y)*u+Y*v)=0 ∧ p ∣ k*(-X*u+v)

theorem four_conditions (p X Y Z k T : R) (hAnn : ∀ v : R, p*v=0 ↔ ∃ w : R, v=T*w) :
    checkedKills p X Y Z k ↔
      k*(Z-X*Y)=0 ∧ k*Y*T=0 ∧ p ∣ k*X ∧ p ∣ k*T := by
  have ht : p*T=0 := (hAnn T).mpr ⟨1,(mul_one T).symm⟩
  constructor
  · intro h
    have h1 := h 1 0 (mul_zero _)
    have h2 := h 0 T ht
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [mul_one,mul_zero,add_zero] using h1.1
    · simpa only [mul_zero,zero_add,mul_assoc] using h2.1
    · simpa only [mul_one,add_zero,mul_neg,dvd_neg] using h1.2
    · simpa only [mul_zero,zero_add] using h2.2
  · rintro ⟨h1,h2,h3,h4⟩ u v hv
    obtain ⟨w,hw⟩ := (hAnn v).mp hv
    constructor
    · rw [hw]
      linear_combination u*h1+w*h2
    · have hp1 : p ∣ -(k*X)*u := dvd_mul_of_dvd_left (dvd_neg.mpr h3) _
      have hp2 : p ∣ k*T*w := dvd_mul_of_dvd_left h4 _
      rw [hw, mul_add]
      have e1 : k*(-X*u)=-(k*X)*u := by ring
      have e2 : k*(T*w)=k*T*w := by ring
      rw [e1,e2]
      exact dvd_add hp1 hp2

-- The symbolic length-seven example needs only the indicated scalar
-- structure of the truncated polynomial ring.
variable (t : R)
def z : R := t^3+t^4
def ux : R := t+t^2+t^3
def yg : R := t^2
def yb : R := t^2+t^3

theorem factors (h2 : (2:R)=0) (h7 : t^7=0) :
    z t*ux t=t^4 ∧ z t*yg t=t^5+t^6 ∧ z t*yb t=t^5 := by
  unfold z ux yg yb
  refine ⟨?_,?_,?_⟩
  · linear_combination (t^5+t^6)*h2+h7
  · ring
  · linear_combination t^6*h2+h7

theorem good_residual : z t-ux t*yg t= -t^5 := by
  unfold z ux yg
  ring

theorem bad_residual (h2 : (2:R)=0) : z t-ux t*yb t= -t^4-t^6 := by
  unfold z ux yb
  linear_combination -t^5*h2

theorem div_p (h7 : t^7=0) : z t ∣ t^3 := by
  refine ⟨1-t+t^2-t^3+t^4-t^5+t^6,?_⟩
  unfold z
  linear_combination -(t^3)*h7

theorem ann_p (h7 : t^7=0)
    (hAnn : ∀ v : R, t^3*v=0 ↔ ∃ w : R, v=t^4*w) (v : R) :
      z t*v=0 ↔ ∃ w : R, v=t^4*w := by
  rw [←hAnn]
  constructor
  · intro hh
    obtain ⟨w,hw⟩ := div_p t h7
    rw [hw]
    linear_combination w*hh
  · intro hh
    unfold z
    linear_combination (1+t)*hh

theorem two_complexes_match (h2 : (2:R)=0) (h7 : t^7=0) :
    Nonempty (AlternatingIso (above (z t) (ux t) (yg t) (z t))
      (aboveAdj (z t) (ux t) (yg t) (z t)) (diag (-(z t)) 0) (diag 0 (-(z t)))) ∧
    Nonempty (AlternatingIso (above (z t) (ux t) (yb t) (z t))
      (aboveAdj (z t) (ux t) (yb t) (z t)) (diag (-(z t)) 0) (diag 0 (-(z t)))) ∧
    Nonempty (AlternatingIso (below (z t) (ux t) (yg t) (z t))
      (belowAdj (z t) (ux t) (yg t) (z t)) (diag 0 (z t)) (diag (z t) 0)) ∧
    Nonempty (AlternatingIso (below (z t) (ux t) (yb t) (z t))
      (belowAdj (z t) (ux t) (yb t) (z t)) (diag 0 (z t)) (diag (z t) 0)) := by
  have hg : z t*(z t-ux t*yg t)=0 := by
    rw [good_residual]
    unfold z
    linear_combination -(t+t^2)*h7
  have hb : z t*(z t-ux t*yb t)=0 := by
    rw [bad_residual t h2]
    unfold z
    linear_combination -(1+t+t^2+t^3)*h7
  exact ⟨⟨above_plateau _ _ _ _ hg⟩,⟨above_plateau _ _ _ _ hb⟩,
    ⟨below_plateau _ _ _ _ hg⟩,⟨below_plateau _ _ _ _ hb⟩⟩

theorem arrow_good (h7 : t^7=0)
    (hAnn : ∀ v : R, t^3*v=0 ↔ ∃ w : R, v=t^4*w) :
    checkedKills (z t) (ux t) (yg t) (z t) (t^2) := by
  apply (four_conditions _ _ _ _ _ (t^4) (ann_p t h7 hAnn)).mpr
  refine ⟨?_,?_,?_,?_⟩
  · rw [good_residual]
    linear_combination -h7
  · unfold yg
    linear_combination t*h7
  · apply (div_p t h7).trans
    refine ⟨1+t+t^2,?_⟩
    unfold ux
    ring
  · apply (div_p t h7).trans
    exact ⟨t^3,by ring⟩

theorem arrow_bad (h2 : (2:R)=0) (h7 : t^7=0)
    (hAnn : ∀ v : R, t^3*v=0 ↔ ∃ w : R, v=t^4*w) :
    checkedKills (z t) (ux t) (yb t) (z t) (t^3) := by
  apply (four_conditions _ _ _ _ _ (t^4) (ann_p t h7 hAnn)).mpr
  refine ⟨?_,?_,?_,?_⟩
  · rw [bad_residual t h2]
    linear_combination -(1+t^2)*h7
  · unfold yb
    linear_combination (t^2+t^3)*h7
  · apply (div_p t h7).trans
    exact ⟨ux t,rfl⟩
  · apply (div_p t h7).trans
    exact ⟨t^4,rfl⟩

theorem good_not_one (h6 : t^6≠0) :
    ¬checkedKills (z t) (ux t) (yg t) (z t) t := by
  intro h
  have hh := (h 1 0 (mul_zero _)).1
  rw [mul_one,mul_zero,add_zero,good_residual] at hh
  apply h6
  linear_combination -hh

theorem bad_not_two (h2 : (2:R)=0) (h6 : t^6≠0) (h7 : t^7=0) :
    ¬checkedKills (z t) (ux t) (yb t) (z t) (t^2) := by
  intro h
  have hh := (h 1 0 (mul_zero _)).1
  rw [mul_one,mul_zero,add_zero,bad_residual t h2] at hh
  apply h6
  linear_combination -hh-t*h7

#print axioms compare_even
#print axioms compare_odd
#print axioms four_conditions
#print axioms factors
#print axioms two_complexes_match
#print axioms arrow_good
#print axioms arrow_bad
#print axioms good_not_one
#print axioms bad_not_two
end OddThreshold419
