import SLPoint
open PowerSeries
namespace Slope
noncomputable section
variable {k : Type} [Field k] {a N : ℕ}

theorem digits {x y : k⟦X⟧} :
    X^N ∣ x-y ↔ ∀ d < N, coeff k d x = coeff k d y := by
  simp only [X_pow_dvd_iff,map_sub,sub_eq_zero]

theorem remove_unit {u z t : k⟦X⟧} (h : IsUnit u) :
    t ∣ u*z ↔ t ∣ z := by
  constructor
  · rintro ⟨r,eq⟩
    obtain ⟨v,hv⟩ := ratio u 1 h
    exact ⟨v*r,by rw [mul_left_comm,←eq,←mul_assoc,mul_comm v,←hv,one_mul]⟩
  exact fun d => dvd_mul_of_dvd_right d _

theorem changed {x u : k⟦X⟧} (lt : a < N) (h : X^N ∣ x-X^a*u) :
    ∃ v, x=X^a*v ∧ X^(N-a) ∣ v-u := by
  obtain ⟨t,e⟩ := h
  refine ⟨u+X^(N-a)*t,?_,?_⟩
  · rw [mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le lt.le]
    exact sub_eq_iff_eq_add'.mp e
  rw [add_sub_cancel_left];exact dvd_mul_right _ _

theorem normalize_pair {x y u b : k⟦X⟧} (hu : IsUnit u) (lt : a < N)
    (hx : X^N ∣ x-X^a*u) (hy : X^N ∣ y-X^a*u*b) :
    ∃ v c, IsUnit v ∧ x=X^a*v ∧ y=X^a*v*c ∧ X^(N-a) ∣ c-b := by
  obtain ⟨v,e,d⟩ := changed lt hx
  have unit : IsUnit v := by
    have h := digits.mp d 0 (by omega)
    simp only [coeff_zero_eq_constantCoeff_apply] at h
    rwa [isUnit_iff_constantCoeff,h,←isUnit_iff_constantCoeff]
  rw [mul_assoc] at hy
  obtain ⟨w,f,g⟩ := changed lt hy
  obtain ⟨c,z⟩ := ratio v w unit
  refine ⟨v,c,unit,e,by rw [f,z,mul_assoc],?_⟩
  apply (remove_unit unit).mp
  rw [mul_sub,←z]
  have h := dvd_sub g (dvd_mul_of_dvd_left d b)
  rwa [sub_mul,sub_sub_sub_cancel_right] at h

theorem normalize {p : Data k} {x : Point k} (lt : p.a < N) (h : Close N x p.pt) :
    ∃ q : Data k, q.a = p.a ∧ q.tag = p.tag ∧ q.pt = x ∧
      X^(N-p.a) ∣ q.b-p.b := by
  cases t : p.tag
  · simp only [Close,Data.pt,vec,t,Bool.false_eq_true,if_false] at h
    obtain ⟨v,c,unit,e,f,d⟩ := normalize_pair p.unit lt h.1 h.2
    exact ⟨⟨p.a,false,v,unit,c,by simp⟩,rfl,rfl,Prod.ext e.symm f.symm,d⟩
  simp only [Close,Data.pt,vec,t,if_true] at h
  obtain ⟨v,c,unit,e,f,d⟩ := normalize_pair p.unit lt h.2 h.1
  have z := digits.mp d 0 (by omega)
  rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,p.inf t] at z
  exact ⟨⟨p.a,true,v,unit,c,fun _ => z⟩,rfl,rfl,Prod.ext f.symm e.symm,d⟩

theorem alter (p : Data k) (c : k⟦X⟧) (h : X^(N-p.a) ∣ c-p.b) :
    Close N (vec p.a p.tag p.u c) p.pt := by
  have d : X^N ∣ X^p.a*p.u*c-X^p.a*p.u*p.b := by
    rw [←mul_sub,mul_assoc]
    apply dvd_trans (pow_dvd_pow _ (show N ≤ p.a+(N-p.a) by omega))
    rw [pow_add]; exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h _)
  cases t : p.tag <;> simp [Close,Data.pt,vec,t,d]

theorem invisible (p : Data k) (le : N ≤ p.a) : Close N (0,0) p.pt := by
  have h := dvd_mul_of_dvd_left (pow_dvd_pow X le) p.u
  cases t : p.tag <;> simp [Close,Data.pt,vec,t,h,dvd_mul_of_dvd_left h p.b]
end
end Slope
