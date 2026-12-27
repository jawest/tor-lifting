import EvenVisible

/-! Sharp signed tests for the distinguished arrow detector.
A family for every q=e+1>=2, including the inseparable q=3 in characteristic 3. -/
namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

theorem high_power {z Z : k⟦X⟧} (dz : X^1 ∣ z) (dZ : X^1 ∣ Z)
    (h : X^n ∣ Z-z) (r : ℕ) : X^(n+r) ∣ Z^(r+1)-z^(r+1) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [show Z^(r+1+1)-z^(r+1+1)=(Z-z)*Z^(r+1)+z*(Z^(r+1)-z^(r+1)) by ring]
    apply dvd_add
    · have v := pow_dvd_pow_of_dvd dZ (r+1)
      rw [pow_one] at v
      rw [pow_add];exact mul_dvd_mul h v
    rw [show n+(r+1)=1+(n+r) by omega,pow_add]
    exact mul_dvd_mul dz ih

theorem move_xz {Q Y Z : k⟦X⟧} (ge : 2≤e+1) (n1 : 1≤n) (en : e+1+2≤n)
    (ox : X^(e+1+2) ∣ x) (oy : X^(e+1) ∣ Y)
    (hx : X^n ∣ Q-x) (hz : X^n ∣ Z-X) :
    X^(n+(e+1+2)) ∣ eqn e Q Y Z-eqn e x Y X := by
  have p : X^(n+(e+1+2)) ∣ Q^2-x^2 := by
    rw [show Q^2-x^2=(Q-x)*((Q-x)+x+x) by ring,pow_add]
    exact mul_dvd_mul hx (dvd_add (dvd_add (dvd_trans (pow_dvd_pow _ en) hx) ox) ox)
  have q : X^(n+(e+1+2)) ∣ (Z-X)*Y^2 := by
    rw [pow_add,sq]
    apply mul_dvd_mul hz
    apply dvd_trans (pow_dvd_pow _ (by omega : e+1+2≤e+1+(e+1)))
    rw [pow_add];exact mul_dvd_mul oy oy
  have dZ : X^1 ∣ Z := by
    simpa using dvd_add (dvd_trans (pow_dvd_pow _ n1) hz) (show X^1 ∣ (X:k⟦X⟧) by simp)
  have h := high_power (show X^1 ∣ (X:k⟦X⟧) by simp) dZ hz (e+1+(e+1))
  rw [show eqn e Q Y Z-eqn e x Y X=Q^2-x^2-(Z-X)*Y^2+
    (Z^(e+1+(e+1)+1)-X^(e+1+(e+1)+1)) by unfold eqn minus plus;ring]
  exact dvd_add (dvd_sub p q) (dvd_trans (pow_dvd_pow _ (by omega)) h)

variable [NeZero (2:k)]

theorem next_digit {Q Y Z : k⟦X⟧} (ge : 2≤e+1) (nn : n=e+1+4)
    (ox : X^(e+1+2) ∣ x) (oy : DJet.Val y (e+1))
    (hx : X^n ∣ Q-x) (hy : X^n ∣ Y-y) (hz : X^n ∣ Z-X)
    (h : X^(n+(e+1+2)) ∣ eqn e Q Y Z)
    (good : X^(n+(e+1+2)) ∣ eqn e x (y+X^n) X) :
    X^(n+1) ∣ Y-(y+X^n) := by
  have dY := (oy.close (by omega : e+1<n) hy).dvd.mpr le_rfl
  have h₁ := move_xz ge (by omega) (by omega) ox dY hx hz
  have h₂ : X^(n+(e+1+2)) ∣ eqn e x Y X := by simpa using dvd_sub h h₁
  have sum : DJet.Val (Y+(y+X^n)) (e+1) := by
    have o : DJet.Val (2:k⟦X⟧) 0 :=
      ⟨2,by rw [isUnit_iff_constantCoeff,map_ofNat];simp [NeZero.ne (2:k)],by simp⟩
    have t : DJet.Val (2*y) (e+1) := by simpa using o.mul oy
    apply t.close (by omega : e+1<n)
    rw [show Y+(y+X^n)-2*y=(Y-y)+X^n by ring]
    exact dvd_add hy (dvd_refl _)
  have oX : DJet.Val (X:k⟦X⟧) 1 := by simpa using (DJet.Val.power (k:=k) 1)
  rw [←cancel (oX.mul sum),show 1+(e+1)+(n+1)=n+(e+1+2) by omega]
  rw [show X*(Y+(y+X^n))*(Y-(y+X^n))=eqn e x (y+X^n) X-eqn e x Y X by
    unfold eqn minus plus;ring]
  exact dvd_sub good h₂

end
end DFour.EvenSplit

namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

theorem d8 (k : Type*) [Field k] [NeZero (2:k)] [CharP k 3] :
    let t := (X:k⟦X⟧)
    let x := t^5+t^6
    let y := t^3-t^6
    let b := t^3+t^6
    DJet.Val (eqn 2 x y t) 11 ∧ DJet.Val (eqn 2 x b t) 10 ∧
    (∃ Y, X^7 ∣ Y-y ∧ eqn 2 x Y t=0 ∧ X^7 ∣ (-Y)-(-y) ∧ eqn 2 x (-Y) t=0) ∧
    (∀ Q Y Z, X^7 ∣ Q-x → X^7 ∣ Y-y → X^7 ∣ Z-t →
      X^12 ∣ eqn 2 Q Y Z → X^8 ∣ Y-(y+t^7)) ∧
    (∀ Q Y Z, X^7 ∣ Q-x → X^7 ∣ Y-(-y) → X^7 ∣ Z-t →
      X^12 ∣ eqn 2 Q Y Z → X^8 ∣ Y-(-y-t^7)) ∧
    (¬Arc 2 7 x b t ∧ ∀ M, At 2 7 M x b t ↔ M≤10) ∧
    (¬Arc 2 7 x (-b) t ∧ ∀ M, At 2 7 M x (-b) t ↔ M≤10) := by
  intro t x y b
  have z3 : (3:k⟦X⟧)=0 := by
    have h := congrArg (C k) (show (3:k)=0 from by simpa using (CharP.cast_eq_zero k 3))
    rwa [map_ofNat,map_zero] at h
  have ox : DJet.Val x 5 := ⟨1+t,by rw [isUnit_iff_constantCoeff];simp [t],by unfold x t;ring⟩
  have oy : DJet.Val y 3 := ⟨1-t^3,by rw [isUnit_iff_constantCoeff];simp [t],by unfold y t;ring⟩
  have oz : DJet.Val t 1 := by simpa [t] using (DJet.Val.power (k:=k) 1)
  have ou : DJet.Val (minus 2 b t) 6 := by
    rw [show minus 2 b t=t^6 by unfold minus b;ring]; exact DJet.Val.power _
  have ov : DJet.Val (plus 2 b t) 3 :=
    ⟨-1+t^3,by rw [isUnit_iff_constantCoeff];simp [t],by unfold plus b t;linear_combination X^3*z3⟩
  have good : DJet.Val (eqn 2 x y t) 11 :=
    ⟨-1+t-t^2,by rw [isUnit_iff_constantCoeff];simp [t], by
      unfold eqn minus plus x y t;linear_combination (X^10+X^11)*z3⟩
  have bad : DJet.Val (eqn 2 x b t) 10 :=
    ⟨-1+2*t+t^2-t^3,by rw [isUnit_iff_constantCoeff];simp [t,map_ofNat],by
      unfold eqn minus plus x b t;ring⟩
  have next : X^12 ∣ eqn 2 x (y+t^7) t := by
    refine ⟨1-t+2*t^2-t^3,?_⟩
    unfold eqn minus plus x y t
    linear_combination X^10*z3
  have force (Q Y Z : k⟦X⟧) (hq : X^7 ∣ Q-x) (hy : X^7 ∣ Y-y) (hz : X^7 ∣ Z-t)
      (h : X^12 ∣ eqn 2 Q Y Z) : X^8 ∣ Y-(y+t^7) :=
    next_digit (e:=2) (by decide) (by decide : 7=2+1+4)
      (ox.dvd.mpr le_rfl) oy hq hy hz h next
  have neg (q Y Z : k⟦X⟧) : eqn 2 q (-Y) Z=eqn 2 q Y Z := by unfold eqn minus plus;ring
  have fail := stop ox (by decide : 5<7) oz ou ov (by decide : 3<capDepth 5 1 6 3) bad
  have ou' : DJet.Val (minus 2 (-b) t) 3 := by
    rw [show minus 2 (-b) t= -(plus 2 b t) by unfold minus plus;ring];exact ov.neg
  have ov' : DJet.Val (plus 2 (-b) t) 6 := by
    rw [show plus 2 (-b) t= -(minus 2 b t) by unfold minus plus;ring];exact ou.neg
  have fail' := stop ox (by decide : 5<7) oz ou' ov' (by decide : 3<capDepth 5 1 3 6) (by rw [neg];exact bad)
  obtain ⟨u,h⟩ := good.dvd.mpr (by decide : 1≤11)
  have du : X^(7+3) ∣ u := by
    have r := good.dvd.mpr le_rfl
    rw [h] at r
    exact (cancel (DJet.Val.power 1) u (7+3)).mp r
  obtain ⟨Y,d,eq⟩ := patch oy (by decide : 3<7) du
  have f : eqn 2 x Y t=0 := by
    rw [pow_one] at h
    unfold eqn minus plus at h ⊢
    change x^2-t*(y-t^3)*(y+t^3)=t*u at h
    linear_combination h-t*eq
  refine ⟨good,bad,⟨Y,d,f,by rw [show -Y- -y= -(Y-y) by ring,dvd_neg]; exact d, by rw [neg,f]⟩,force,?_,fail,fail'⟩
  intro Q W Z dx dy dz hq
  have yy : X^7 ∣ (-W)-y := by rw [show -W-y= -(W- -y) by ring,dvd_neg];exact dy
  have a := force Q (-W) Z dx yy dz (by rw [neg];exact hq)
  rw [show W-(-y-t^7)= -(-W-(y+t^7)) by ring,dvd_neg]
  exact a

end
end DFour.EvenSplit

#print axioms DFour.EvenSplit.high_power
#print axioms DFour.EvenSplit.move_xz
#print axioms DFour.EvenSplit.next_digit
#print axioms DFour.EvenSplit.d8
