import D6Visible

namespace DFour.Six
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

/-- A genuine cancellation branch. There is no x-only correction even
one digit past the guaranteed residual. A y-only correction is enough. -/
theorem correction (k : Type*) [Field k] [NeZero (2:k)] [CharP k 3] :
    let t := (X:k⟦X⟧)
    let x := t^4+t^5
    let y := t^2-t^5
    DJet.Val (minus y t) 5 ∧ DJet.Val (plus y t) 2 ∧ DJet.Val (eqn x y t) 9 ∧
    (∀ q, X^6 ∣ q-x → ¬ X^10 ∣ eqn q y t) ∧
    (∃ Y, X^6 ∣ Y-y ∧ eqn x Y t=0) ∧
    (∃ Y, X^6 ∣ Y-(-y) ∧ eqn x Y t=0) := by
  intro t x y
  have z3 : (3:k⟦X⟧)=0 := by
    have h := congrArg (C k) (show (3:k)=0 from by simpa using (CharP.cast_eq_zero k 3))
    rwa [map_ofNat,map_zero] at h
  have ox : DJet.Val x 4 :=
    ⟨1+t,by rw [isUnit_iff_constantCoeff];simp [t],by unfold x t;ring⟩
  have oy : DJet.Val y 2 :=
    ⟨1-t^3,by rw [isUnit_iff_constantCoeff];simp [t],by unfold y t;ring⟩
  have ov : DJet.Val (plus y t) 2 :=
    ⟨-1-t^3,by rw [isUnit_iff_constantCoeff];simp [t],by unfold plus y t;linear_combination X^2*z3⟩
  have g : DJet.Val (eqn x y t) 9 :=
    ⟨-1+t-t^2,by rw [isUnit_iff_constantCoeff];simp [t],by
      unfold eqn minus plus x y t;linear_combination (X^8+X^9)*z3⟩
  refine ⟨?_,ov,g,?_,?_⟩
  · rw [show minus y t= -t^5 by unfold minus y;ring]
    exact (DJet.Val.power 5).neg
  · intro q d h
    have b : X^10 ∣ eqn q y t-eqn x y t := by
      rw [show eqn q y t-eqn x y t=(q-x)*((q-x)+x+x) by unfold eqn;ring,
        show (10:ℕ)=6+4 by decide,pow_add]
      have p := ox.dvd.mpr le_rfl
      exact mul_dvd_mul d (dvd_add (dvd_add (dvd_trans (pow_dvd_pow _ (by decide)) d) p) p)
    have bd : X^10 ∣ eqn x y t := by simpa using dvd_sub h b
    exact (by decide : ¬ (10:ℕ)≤9) (g.dvd.mp bd)
  obtain ⟨u,h⟩ := g.dvd.mpr (by decide : 1≤9)
  have du : X^(6+2) ∣ u := by
    have r := g.dvd.mpr le_rfl
    rw [h] at r
    exact (cancel (DJet.Val.power 1) u (6+2)).mp r
  obtain ⟨Y,d,e⟩ := patch oy (by decide : 2<6) du
  have f : eqn x Y t=0 := by
    unfold eqn minus plus at h ⊢
    rw [pow_one] at h
    change x^2-t*(y-t^2)*(y+t^2)=t*u at h
    linear_combination h-t*e
  exact ⟨⟨Y,d,f⟩,⟨-Y,by rw [show -Y- -y= -(Y-y) by ring,dvd_neg];exact d,by
    rw [show eqn x (-Y) t=eqn x Y t by unfold eqn minus plus;ring,f]⟩⟩

end
end DFour.Six

#print axioms DFour.Six.correction
