import SLNormal
open PowerSeries
namespace Slope
noncomputable section
variable {k : Type} [Field k] {a N M : ℕ}

def wedge (x y : Point k) := x.1*y.2-x.2*y.1
def Data.dig (p : Data k) (d : ℕ) := (p.tag,coeff k d p.b)

theorem wedge_unit (p q : Data k) :
    ∃ u : k⟦X⟧, IsUnit u ∧ wedge p.pt q.pt =
      X^(p.a+q.a)*u*(if p.tag=q.tag then q.b-p.b else 1) := by
  cases x : p.tag <;> cases y : q.tag
  · refine ⟨p.u*q.u,p.unit.mul q.unit,?_⟩
    simp [wedge,Data.pt,vec,x,y,pow_add];ring
  · have h : IsUnit (1-p.b*q.b) := by
      rw [isUnit_iff_constantCoeff]
      simp [q.inf y]
    refine ⟨p.u*q.u*(1-p.b*q.b),(p.unit.mul q.unit).mul h,?_⟩
    simp [wedge,Data.pt,vec,x,y,pow_add];ring
  · have h : IsUnit (p.b*q.b-1) := by
      rw [isUnit_iff_constantCoeff]
      simp [p.inf x]
    refine ⟨p.u*q.u*(p.b*q.b-1),(p.unit.mul q.unit).mul h,?_⟩
    simp [wedge,Data.pt,vec,x,y,pow_add];ring
  refine ⟨-(p.u*q.u),(p.unit.mul q.unit).neg,?_⟩
  simp [wedge,Data.pt,vec,x,y,pow_add];ring

theorem unshift {u z : k⟦X⟧} (hu : IsUnit u) :
    X^M ∣ X^a*u*z ↔ X^(M-a) ∣ z := by
  by_cases low : M ≤ a
  · rw [Nat.sub_eq_zero_of_le low,pow_zero]
    exact iff_of_true (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ low) _) _)
      (one_dvd _)
  conv_lhs => lhs; rw [←Nat.add_sub_of_le (show a ≤ M by omega),pow_add]
  rw [mul_assoc (X^a) u, mul_dvd_mul_iff_left (pow_ne_zero a X_ne_zero),remove_unit hu]

theorem edge_iff (p q : Data k) :
    X^M ∣ wedge p.pt q.pt ↔
      ∀ d, d+p.a+q.a < M → p.dig d = q.dig d := by
  obtain ⟨u,hu,h⟩ := wedge_unit p q
  rw [h,unshift hu]
  by_cases t : p.tag=q.tag
  · rw [if_pos t,digits]
    constructor
    · intro z d lt
      exact Prod.ext t (z d (by omega)).symm
    intro z d lt
    exact (congrArg Prod.snd (z d (by omega))).symm
  rw [if_neg t]
  constructor
  · intro z d lt
    have bad := X_pow_dvd_iff.mp z 0 (by omega)
    simp at bad
  intro z
  have u0 : M ≤ p.a+q.a := by
    by_contra! lt
    exact t (congrArg Prod.fst (z 0 (by omega)))
  rw [Nat.sub_eq_zero_of_le u0,pow_zero]
end
end Slope
