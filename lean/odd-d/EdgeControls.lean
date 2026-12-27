import EdgeNegative
import Mathlib.Algebra.Field.ZMod
namespace DFour.Odd.Edge
noncomputable section
open PowerSeries Orders Shift
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : NeZero (2:ZMod 5) := ⟨by decide⟩
abbrev F5 := ZMod 5
abbrev S5 := F5⟦X⟧
def u5 (c : F5) := (1:S5)+C F5 c*X^2
def y5 (c : F5) := X^12*u5 c
def z5 (c : F5) := X^4*C F5 c

theorem neg_test {c : F5} (hc : c≠0) :
    PairDecision 8 4 1 15 1 0 (y5 c) (X^8) ∧
    (∀ W, ShowU 15 7 3 1 (y5 c) (X^8) (X^8) W ↔ X^3 ∣ u5 c-W) ∧
    Decides 3 15 0 (y5 c) (X^8) (∃ w : F5, w^2=2*c) 34 := by
  have hu : IsUnit (u5 c) := by rw [isUnit_iff_constantCoeff];simp [u5]
  have hm : 4+4≤8 := by decide
  have hl : 8=(1+1)*4 := rfl
  have hn : 15+1=8+4+4 := rfl
  have he : 1<4 := by decide
  have hA : IsUnit (1:S5) := isUnit_one
  have pd := pair_decision hm hl hn he (dvd_zero _) hA hu
  have rd := (negative hm hl hn he hA hu).2.1
  obtain ⟨tie,prod,_⟩ := geometry hm hl hn he hA hu
  rw [mul_one] at pd rd tie prod
  simp only [pow_one] at rd
  refine ⟨pd,rd,?_⟩
  let L := 2*C F5 c+(C F5 c)^2*X^2
  have cc : constantCoeff F5 L=2*c := by simp [L,map_ofNat]
  have ul : IsUnit L := by
    rw [isUnit_iff_constantCoeff,cc,isUnit_iff_ne_zero];exact mul_ne_zero (by decide) hc
  have ey : X^8*((y5 c)^2-(X^8)^3)=X^34*L := by
    change X^(4+4)*((X^(8+4)*u5 c)^2-(X^(4+4))^(1+1+1))=_
    rw [prod,show 1*((u5 c)^2-(1:S5)^(1+1+1))=X^2*L by unfold u5 L;ring,
      ←mul_assoc,←pow_add]
  have r := Wide.finite_cancel (x:=0) (dvd_zero _) tie (by decide : 34<4+4+(15+(8+4))) ey ul
  rw [and_iff_right (by decide : 2*15≤34),cc] at r
  have e : Profile.Fits (34-2*15) (2*c) ↔ ∃ w : F5, w^2=2*c :=
    ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨2,rfl,h⟩⟩
  rwa [e] at r

theorem dom_test {c : F5} (hc : c≠0) :
    ShowZ 5 2 0 (X^3) (z5 c) (z5 c) 0 ∧
    (∀ W, ShowA 5 2 4 (X^3) (z5 c) (z5 c) W ↔ constantCoeff F5 W=c) ∧
    Decides 3 5 0 (X^3) (z5 c) (∃ w : F5, w^2=c) 10 := by
  have e : z5 c=X^4*C F5 c := rfl
  have hu : IsUnit (C F5 c) := by rw [isUnit_iff_constantCoeff,constantCoeff_C,isUnit_iff_ne_zero];exact hc
  have l : 3+3<4*(1+1+1) := by decide
  have va : 4<5 := by decide
  have vb : 3<5 := by decide
  obtain ⟨h,r⟩ := dominant va vb hu isUnit_one e (mul_one (X^3)).symm l (by decide)
  have g := left_rule va vb hu isUnit_one e (mul_one (X^3)).symm (dvd_zero _) l
  rw [pow_one] at r h
  refine ⟨?_,?_,?_⟩
  · rw [ShowZ,scalar_read h,agreeM vb.le,mul_zero,sub_zero]
    exact dvd_trans (pow_dvd_pow _ (by decide : 3≤4)) (dvd_mul_right _ _)
  · intro W
    rw [r,show (5:ℕ)-4=1 by decide,pow_one,X_dvd_iff,map_sub,constantCoeff_C,sub_eq_zero,eq_comm]
  rw [and_iff_right (by decide : 2*5≤4+(3+3)),and_iff_right (show Even 4 from ⟨2,rfl⟩),constantCoeff_C] at g
  exact g

theorem signed :
    Arc 3 15 0 (y5 3) (X^8) ∧ Decides 3 15 0 (y5 1) (X^8) False 34 ∧
    Arc 3 5 0 (X^3) (z5 1) ∧ Decides 3 5 0 (X^3) (z5 2) False 10 := by
  refine ⟨(neg_test (c:=3) (by decide)).2.2.1.mpr ⟨1,by decide⟩,?_,
    (dom_test (c:=1) (by decide)).2.2.1.mpr ⟨1,by decide⟩,?_⟩
  · have r := (neg_test (c:=1) (by decide)).2.2
    rwa [iff_false_intro (by decide : ¬∃ w : F5, w^2=2*1)] at r
  have r := (dom_test (c:=2) (by decide)).2.2
  rwa [iff_false_intro (by decide : ¬∃ w : F5, w^2=2)] at r
end
end DFour.Odd.Edge
#print axioms DFour.Odd.Edge.neg_test
#print axioms DFour.Odd.Edge.dom_test
#print axioms DFour.Odd.Edge.signed
