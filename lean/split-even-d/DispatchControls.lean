import EvenDispatch
namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

open Dispatch (Len Exponents)

/-- With one fixed centered pair (y,z), all three positive lengths
    and the distinguished image exponent agree at x=0 and x=T^2. -/
theorem collision (k : Type*) [Field k] [NeZero (2:k)] :
    let t := (X:k⟦X⟧)
    let z := -t^2
    let u := minus 1 t z
    let v := plus 1 t z
    (¬ X^3 ∣ t^2) ∧ Data 3 0 z u v 1 1 1 1 ∧ Data 3 (t^2) z u v 1 1 1 1 ∧
    (∀ m, At 1 3 m 0 t z ↔ m≤4) ∧ (∀ m, At 1 3 m (t^2) t z ↔ m≤4) := by
  intro t z u v
  have oz : DJet.Val z 2 := (DJet.Val.power 2).neg
  have ou : DJet.Val u 1 :=
    ⟨1-t^3,by rw [isUnit_iff_constantCoeff];simp [t],by unfold u minus z t;ring⟩
  have ov : DJet.Val v 1 :=
    ⟨1+t^3,by rw [isUnit_iff_constantCoeff];simp [t],by unfold v plus z t;ring⟩
  have ox : DJet.Val (t^2) 2 := DJet.Val.power 2
  have V : DJet.Val (eqn 1 (t^2) t z) 4 :=
    ⟨2-t^6,by rw [isUnit_iff_constantCoeff];simp [t,map_ofNat,NeZero.ne (2:k)],
      by unfold eqn minus plus z t;ring⟩
  have V0 : X^3 ∣ (0:k⟦X⟧)^2-z*u*v := by
    simpa using ((oz.mul ou).mul ov).dvd.mpr (by decide : 3≤2+1+1)
  have A := Boundary.visible oz (by decide : 2≤3)
  have B := Boundary.visible ou (by decide : 1≤3)
  have C := Boundary.visible ov (by decide : 1≤3)
  refine ⟨fun h => (by decide : ¬3≤2) (ox.dvd.mp h),?_,?_,
    (early (e:=1) (y:=t) (dvd_zero _) A B C (by decide) (by decide) (by decide) (by decide)).2,
    (stop ox (by decide : 2<3) oz ou ov (by decide : 1<capDepth 2 2 1 1) V).2⟩
  · obtain ⟨r,s,t',i,d⟩ := exists_data 3 0 z u v
    obtain ⟨_,R,S,T,_,I⟩ := from_zero (dvd_zero _) V0 A B C d
    have ii := I (by decide)
    obtain rfl : r=1 := R
    obtain rfl : s=1 := S
    obtain rfl : t'=1 := T
    obtain rfl : i=1 := by omega
    exact d
  obtain ⟨r,s,t',i,d⟩ := exists_data 3 (t^2) z u v
  obtain ⟨R,S,T,I⟩ := lengths (e:=1) (y:=t) ox (by decide : 2<3) oz ou ov d
    (by decide : 1≤capDepth 2 2 1 1) (V.dvd.mpr le_rfl) (Or.inr V)
  obtain rfl : r=1 := R
  obtain rfl : s=1 := S
  obtain rfl : t'=1 := T
  have low := image_lower (n:=3) (j:=1) ox V (by decide) (oz.dvd.mpr (by decide : 1≤2))
    (ou.dvd.mpr le_rfl) le_rfl le_rfl ((d.2 i).mpr le_rfl)
  obtain rfl : i=1 := by omega
  exact d

/-- Centering really matters even with x fixed at zero. -/
theorem center_collision (k : Type*) [Field k] :
    let t := (X:k⟦X⟧)
    Data 3 0 t (minus 1 t t) (plus 1 t t) 0 0 0 0 ∧
    Data 3 (0:k⟦X⟧) 0 (minus 1 1 0) (plus 1 1 0) 0 0 0 0 ∧
    (¬ Arc 1 3 0 t t ∧ ∀ m, At 1 3 m 0 t t ↔ m≤3) ∧ Arc 1 3 (0:k⟦X⟧) 1 0 := by
  intro t
  have o : DJet.Val (1:k⟦X⟧) 0 := ⟨1,isUnit_one,by simp⟩
  have ot : DJet.Val t 1 := by simpa [t] using (DJet.Val.power (k:=k) 1)
  have ou : DJet.Val (minus 1 t t) 1 :=
    ⟨1-t,by rw [isUnit_iff_constantCoeff];simp [t],by unfold minus t;ring⟩
  have ov : DJet.Val (plus 1 t t) 1 :=
    ⟨1+t,by rw [isUnit_iff_constantCoeff];simp [t],by unfold plus t;ring⟩
  have a := Boundary.visible ot (by decide : 1≤3)
  have b := Boundary.visible ou (by decide : 1≤3)
  have c := Boundary.visible ov (by decide : 1≤3)
  have zero {U V W : k⟦X⟧} {a b c : ℕ} (A : Boundary.Ord 3 U a)
      (B : Boundary.Ord 3 V b) (C : Boundary.Ord 3 W c) (eq : a+b+c=3)
      (jet : X^3 ∣ (0:k⟦X⟧)^2-U*V*W) : Data 3 0 U V W 0 0 0 0 := by
    obtain ⟨r,s,t',i,d⟩ := exists_data 3 0 U V W
    obtain ⟨R,S,T,_⟩ := recovery (dvd_zero _) jet A B C d
    have bound : i≤r := by
      apply (d.2 _).mp
      intro p;rw [←map_smul,(d.1.1 r).mpr le_rfl p];exact map_zero _
    obtain rfl : r=0 := by omega
    obtain rfl : s=0 := by omega
    obtain rfl : t'=0 := by omega
    obtain rfl : i=0 := by omega
    exact d
  refine ⟨zero a b c rfl (by simpa using ((ot.mul ou).mul ov).dvd.mpr le_rfl),?_,
    early (dvd_zero _) a b c (by decide) (by decide) (by decide) (by decide),
    hide (dvd_zero _) (Or.inl (dvd_zero _))⟩
  have ord := Boundary.visible o (by decide : 0≤3)
  exact zero (Boundary.hidden (dvd_zero _)) (by simpa [minus] using ord : Boundary.Ord 3
    (minus 1 (1:k⟦X⟧) 0) 0) (by simpa [plus] using ord : Boundary.Ord 3
    (plus 1 (1:k⟦X⟧) 0) 0) rfl (by simp)

/-- Without a visibility input the three lengths alone can make
    a liftable and a nonliftable jet agree, even below 2n. -/
theorem need_arrow (k : Type*) [Field k] [NeZero (2:k)] :
    let t := (X:k⟦X⟧)
    let z := t^2
    let u := minus 1 z z
    let v := plus 1 z z
    Data 4 0 z u v 2 2 2 2 ∧
    (∃ i, Data 4 (t^3) z u v 2 2 2 i ∧ i≤1) ∧
    (¬ Arc 1 4 0 z z ∧ ∀ m, At 1 4 m 0 z z ↔ m≤6) ∧ Arc 1 4 (t^3) z z := by
  intro t z u v
  have oz : DJet.Val z 2 := DJet.Val.power 2
  have ou : DJet.Val u 2 :=
    ⟨1-t^2,by rw [isUnit_iff_constantCoeff];simp [t],by unfold u minus z t;ring⟩
  have ov : DJet.Val v 2 :=
    ⟨1+t^2,by rw [isUnit_iff_constantCoeff];simp [t],by unfold v plus z t;ring⟩
  have ox : DJet.Val (t^3) 3 := DJet.Val.power 3
  have V : X^(4+3) ∣ eqn 1 (t^3) z z := by
    rw [show eqn 1 (t^3) z z=t^10 by unfold eqn minus plus z;ring]
    exact pow_dvd_pow _ (by decide : 4+3≤10)
  have V0 : X^4 ∣ (0:k⟦X⟧)^2-z*u*v := by
    simpa using ((oz.mul ou).mul ov).dvd.mpr (by decide : 4≤2+2+2)
  have A := Boundary.visible oz (by decide : 2≤4)
  have B := Boundary.visible ou (by decide : 2≤4)
  have C := Boundary.visible ov (by decide : 2≤4)
  refine ⟨?_,?_,early (e:=1) (y:=z) (dvd_zero _) A B C (by decide) (by decide)
    (by decide) (by decide),fix ox (by decide : 3<4) oz ou ov (by decide : 3=capDepth 3 2 2 2) V⟩
  · obtain ⟨r,s,t',i,d⟩ := exists_data 4 0 z u v
    obtain ⟨_,R,S,T,_,I⟩ := from_zero (dvd_zero _) V0 A B C d
    have ii := I (by decide)
    obtain rfl : r=2 := R
    obtain rfl : s=2 := S
    obtain rfl : t'=2 := T
    obtain rfl : i=2 := by omega
    exact d
  obtain ⟨r,s,t',i,d⟩ := exists_data 4 (t^3) z u v
  obtain ⟨R,S,T,I⟩ := lengths (e:=1) (y:=z) ox (by decide : 3<4) oz ou ov d
    (by decide : 3≤capDepth 3 2 2 2) V (Or.inl (by decide))
  obtain rfl : r=2 := R
  obtain rfl : s=2 := S
  obtain rfl : t'=2 := T
  exact ⟨i,d,by omega⟩

end
end DFour.EvenSplit


#print axioms DFour.EvenSplit.collision
#print axioms DFour.EvenSplit.center_collision
#print axioms DFour.EvenSplit.need_arrow
