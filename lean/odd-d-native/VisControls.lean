import VisFinish
import Mathlib.Algebra.Field.ZMod

namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders Shift

theorem back_chain {R : Type*} [CommRing R] (x y z u : R) (v : Four R) :
    rawG y u (md x y z u v)=d x z (y^2-z*u^2) (rawG y u v) ∧
    rawG y u (me x y z u v)=e x z (y^2-z*u^2) (rawG y u v) ∧
    rawT z (md x y z u v)=md x y z u (rawT z v) ∧
    rawT z (me x y z u v)=me x y z u (rawT z v) := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext <;> simp [md,me,d,e,mat,dm,rawG,rawT] <;> ring

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : NeZero (2:ZMod 5) := ⟨by decide⟩
abbrev F5 := ZMod 5
abbrev S5 := F5⟦X⟧
def Y5 (v : F5) : S5 := X^6*(1+C F5 v*X^2)

theorem d5 (v : F5) :
    Basic 10 4 6 8 (X^9) (Y5 v) (X^4) (X^4) ∧
    At 3 10 18 (X^9) (Y5 v) (X^4) ∧
    (Signal 10 4 2 1 (X^9) (Y5 v) (X^4) (X^4) ↔ 1-2*v=0) ∧
    (Arc 3 10 (X^9) (Y5 v) (X^4) ↔ 1-2*v=0) ∧
    (At 3 10 19 (X^9) (Y5 v) (X^4) ↔ 1-2*v=0) := by
  let R := 1-2*C F5 v-C F5 v^2*X^2
  have eq : F 3 (X^9) (Y5 v) (X^4)=X^18*R := by rw [F];unfold R Y5;ring
  have t : X^18 ∣ F 3 (X^9) (Y5 v) (X^4) := ⟨R,eq⟩
  have high19 : X^19 ∣ F 3 (X^9) (Y5 v) (X^4) ↔ 1-2*v=0 := by
    rw [eq, show 19=18+1 by rfl,cancel (DJet.Val.power _),pow_one,X_dvd_iff]
    simp [R,map_ofNat]
  have ox := DJet.Val.power (k:=F5) 9
  have oz : Tr 10 4 ((X:S5)^4) := ⟨by decide,dvd_refl _,fun _ => DJet.Val.power _⟩
  have yy : DJet.Val (Y5 v) 6 :=
    ⟨1+C F5 v*X^2,by rw [isUnit_iff_constantCoeff];simp,rfl⟩
  have oy : Tr 10 6 (Y5 v) := ⟨by decide,yy.dvd.mpr le_rfl,fun _ => yy⟩
  have ln : 9<10 := by decide
  have jet := dvd_trans (pow_dvd_pow _ (by decide : 10≤18)) t
  have bs := (basic (m:=1) ox ln oz oy jet (by decide : 8≤depth 3 9 4 6)
    (by decide)).mpr t
  have h := high (by decide : 0<1) ox ln oz oy (by decide : 9≤depth 3 9 4 6)
    (by decide) (by decide) t
  rw [pow_one] at bs h
  exact ⟨bs,(geometric (by decide : 3≤3) ox ln oz oy
    (by decide : 8≤depth 3 9 4 6)).mpr t,h.trans high19,
    (arc (by decide : 3≤3) ox ln oz oy).trans high19,
    (geometric (by decide : 3≤3) ox ln oz oy (by decide : 9≤depth 3 9 4 6)).trans high19⟩

theorem deep_pair :
    Signal 10 4 2 1 (X^9) (Y5 3) (X^4) (X^4) ∧ Arc 3 10 (X^9) (Y5 3) (X^4) ∧
    ¬ Signal 10 4 2 1 (X^9) (Y5 1) (X^4) (X^4) ∧ ¬ At 3 10 19 (X^9) (Y5 1) (X^4) := by
  rw [(d5 3).2.2.1,(d5 3).2.2.2.1,(d5 1).2.2.1,(d5 1).2.2.2.2]
  decide

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : NeZero (2:ZMod 3) := ⟨by decide⟩
abbrev F3 := ZMod 3
abbrev S3 := F3⟦X⟧
def Y7 (v : F3) : S3 := X^5*(1+C F3 v*X)
def Z7 := -((X:S3)^2)

theorem d7 (v : F3) :
    Endpoint 8 2 5 (X^6) (Y7 v) Z7 (Z7^2) ∧
    At 5 8 13 (X^6) (Y7 v) Z7 ∧
    (Test 8 1 (X^6) (Y7 v) Z7 (Z7^2) ↔ v=0) ∧
    (Arc 5 8 (X^6) (Y7 v) Z7 ↔ v=0) ∧
    (At 5 8 14 (X^6) (Y7 v) Z7 ↔ v=0) := by
  let R := 2*C F3 v+C F3 v^2*X
  have three : (3:S3)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C F3) (show (3:F3)=0 by decide)
  have eq : F 5 (X^6) (Y7 v) Z7=X^13*R := by
    rw [F];unfold R Y7 Z7;linear_combination X^12*three
  have t : X^13 ∣ F 5 (X^6) (Y7 v) Z7 := ⟨R,eq⟩
  have high14 : X^14 ∣ F 5 (X^6) (Y7 v) Z7 ↔ v=0 := by
    rw [eq,show 14=13+1 by rfl,cancel (DJet.Val.power _),pow_one,X_dvd_iff]
    simp [R,map_ofNat,mul_eq_zero,show (2:F3)≠0 by decide]
  have ox := DJet.Val.power (k:=F3) 6
  have zz : DJet.Val Z7 2 := ⟨-1,isUnit_one.neg,by simp [Z7]⟩
  have oz : Tr 8 2 Z7 := ⟨by decide,zz.dvd.mpr le_rfl,fun _ => zz⟩
  have yy : DJet.Val (Y7 v) 5 := ⟨1+C F3 v*X,by rw [isUnit_iff_constantCoeff];simp,rfl⟩
  have oy : Tr 8 5 (Y7 v) := ⟨by decide,yy.dvd.mpr le_rfl,fun _ => yy⟩
  have ln : 6<8 := by decide
  have jet := dvd_trans (pow_dvd_pow _ (by decide : 8≤13)) t
  have ep := (endpoint (m:=2) ox ln oz oy jet (by decide : 5≤max 2 5)
    (by decide) (by decide)).mpr t
  have bs := basic (m:=2) ox ln oz oy jet (by decide : 6≤depth 5 6 2 5) (by decide)
  change (Endpoint 8 2 5 (X^6) (Y7 v) Z7 (Z7^2) ∧
    (5<6 → Test 8 1 (X^6) (Y7 v) Z7 (Z7^2))) ↔ _ at bs
  rw [and_iff_right ep,iff_of_true (by decide : 5<6) trivial,true_implies] at bs
  exact ⟨ep,(geometric (by decide : 3≤5) ox ln oz oy
    (by decide : 5≤depth 5 6 2 5)).mpr t,bs.trans high14,
    (arc (by decide : 3≤5) ox ln oz oy).trans high14,
    (geometric (by decide : 3≤5) ox ln oz oy (by decide : 6≤depth 5 6 2 5)).trans high14⟩

theorem bad_char :
    Test 8 1 (X^6) (Y7 0) Z7 (Z7^2) ∧ Arc 5 8 (X^6) (Y7 0) Z7 ∧
    ¬ Test 8 1 (X^6) (Y7 1) Z7 (Z7^2) ∧ ¬ At 5 8 14 (X^6) (Y7 1) Z7 := by
  rw [(d7 0).2.2.1,(d7 0).2.2.2.1,(d7 1).2.2.1,(d7 1).2.2.2.2]
  decide
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.back_chain
#print axioms DFour.Odd.Vis.d5
#print axioms DFour.Odd.Vis.deep_pair
#print axioms DFour.Odd.Vis.d7
#print axioms DFour.Odd.Vis.bad_char
