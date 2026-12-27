import SeriesVal419
import OddDiagram419

noncomputable section
namespace OddSeries419
open OddCentral419 OddThreshold419 AToricPlateauRing419
open AToricJetSpecialize419 (D t t_power_zero)
set_option maxHeartbeats 600000
variable (k : Type) [Field k] {N i s c u b d : ℕ}
local notation "τ" => t k N
local notation "J" => D k N

open OddDiagram419 (trans symm)

section
variable {R : Type} [CommRing R] {p a b : R} {D E : M R}

/-- The second output coordinate of the rank-one model vanishes. Its row
in an equivalence would therefore kill both nonzero factors. -/
theorem diagonal_forces_zero (ha : p ∣ a)
    (e : AlternatingIso (diag (-p) a) D (diag (-p) 0) E) : a=0 := by
  have c : e.even * diag (-p) a = diag (-p) 0 * e.odd := by
    have h := congrArg (fun w : M R => w * e.odd) e.comp1
    simpa only [Matrix.mul_assoc (e.even * diag (-p) a),e.odd_r,Matrix.mul_one] using h
  have h₀ := congrArg (fun m : M R => m 1 0) c
  have h₁ := congrArg (fun m : M R => m 1 1) c
  have he := congrArg (fun m : M R => m 1 1) e.even_l
  simp [diag,Matrix.mul_apply,Fin.sum_univ_two] at h₀ h₁ he
  obtain ⟨w,hw⟩ := ha
  have h : e.even 1 0*a=0 := by linear_combination e.even 1 0*hw+w*h₀
  linear_combination e.evenInv 0 1*h + e.evenInv 1 1*h₁ - a*he

def normal (p X Y Z : R) :
    AlternatingIso (above p X Y Z) (aboveAdj p X Y Z)
      (diag (-p) (p*(Z-X*Y))) (diag (p*(Z-X*Y)) (-p)) where
  even := lower X
  evenInv := lower (-X)
  odd := upper Y
  oddInv := upper (-Y)
  even_l := lower_inv X
  even_r := by simpa only [neg_neg] using lower_inv (-X)
  odd_l := upper_inv Y
  odd_r := by simpa only [neg_neg] using upper_inv (-Y)
  comp1 := above_d1 _ _ _ _
  comp2 := above_d2 _ _ _ _

theorem sharp {X Y W Z : R} (g : p*(Z-X*Y)=0) :
    Nonempty (AlternatingIso (above p X Y Z) (aboveAdj p X Y Z)
      (above p X W Z) (aboveAdj p X W Z)) ↔ p*(Z-X*W)=0 := by
  constructor
  · rintro ⟨e⟩
    exact diagonal_forces_zero (dvd_mul_right p _)
      (trans (symm (normal p X W Z)) (trans (symm e) (above_plateau _ _ _ _ g)))
  · exact fun h => ⟨trans (above_plateau _ _ _ _ g) (symm (above_plateau _ _ _ _ h))⟩

end

theorem sharp_center (hs : s ≤ u) (hu : u ≤ b) (hb : b < d) (hc : u+b=2*s+c) :
    Nonempty (AlternatingIso
      (above (τ^s) (τ^(u-s)) (τ^(b-s)) (τ^c))
      (aboveAdj (τ^s) (τ^(u-s)) (τ^(b-s)) (τ^c))
      (above (τ^s) (τ^(u-s)) (τ^(b-s)+τ^(d-s)) (τ^c))
      (aboveAdj (τ^s) (τ^(u-s)) (τ^(b-s)+τ^(d-s)) (τ^c))) ↔ N+s ≤ u+d := by
  have e : τ^s*(τ^c-τ^(u-s)*τ^(b-s))=0 := by
    rw [←pow_add,show u-s+(b-s)=c by omega,sub_self,mul_zero]
  rw [sharp e,mul_add,←pow_add,←pow_add,show u-s+(b-s)=c by omega,
    sub_add_eq_sub_sub,sub_self,zero_sub,mul_neg (τ^s) (τ^(u-s+(d-s))),←pow_add,
    neg_eq_zero,zero_pow]
  omega

end OddSeries419
