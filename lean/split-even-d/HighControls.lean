import EvenComplete
import Mathlib.Algebra.Field.ZMod
namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

open Dispatch (Len Exponents)
open Dispatch (Digit ResidueOK digit_iff residue_ok)
open Profile (Fits)
variable {d : ℕ}

/-- Split D8. At N=21 take z=T^6, y=T^18+c T^(18+h).
The test examines the actual opposite arrows, not just valuations. -/
def sample (h : ℕ) (c : k) : k⟦X⟧ := X^18+X^(18+h)*C k c

theorem fixture [NeZero (2:k)] {h : ℕ} (lo : 0<h) (up : h≤2) (c : k) (hc : c≠0) :
    let z := (X:k⟦X⟧)^6
    let y := sample h c
    let u := minus 2 y z
    let v := plus 2 y z
    ∃ i, Data 21 0 z u v 6 (18+h) 18 i ∧ External 21 6 (18+h) 18 (6+(18+h)-i) ∧
      (∀ p, Digits (cut 21 z) (cut 21 u) (cut 21 v) 6 (18+h) 18 h p ↔ p=(1,c,2)) ∧
      (Criterion (cut 21 y) (cut 21 z) (cut 21 u) (cut 21 v) 6 (18+h) 18 i ↔ Fits h (c*2)) ∧
      Last 21 6 (18+h) 18 i=42+h ∧ Decides 2 21 0 y z (Fits h (c*2)) (42+h) := by
  intro z y u v
  let V := 2+X^h*C k c
  have ez : z=X^6*1 := by simp [z]
  have eu : u=X^(18+h)*C k c := by unfold u y z minus sample; ring
  have ev : v=X^18*V := by unfold v y z plus sample V;rw [pow_add];ring
  have cv : constantCoeff k V=2 := by simp [V,map_ofNat,zero_pow lo.ne']
  have A : DJet.Val z 6 := DJet.Val.power _
  have B : DJet.Val u (18+h) :=
    ⟨C k c,by rw [isUnit_iff_constantCoeff,constantCoeff_C,isUnit_iff_ne_zero];exact hc,eu⟩
  have E : DJet.Val v 18 :=
    ⟨V,by rw [isUnit_iff_constantCoeff,cv,isUnit_iff_ne_zero];exact NeZero.ne _,ev⟩
  have an : 6<21 := by decide
  have bn : 18+h<21 := by omega
  have cn : 18<21 := by decide
  have sum : 6+(18+h)+18=2*21+h := by omega
  have high : High 2 21 0 y z := by
    change X^21 ∣ (0:k⟦X⟧) ∧ ¬ X^21 ∣ z ∧ ¬ X^21 ∣ u ∧ ¬ X^21 ∣ v ∧ X^(21+21) ∣ z*u*v
    rw [A.dvd,B.dvd,E.dvd,((A.mul B).mul E).dvd]
    exact ⟨dvd_zero _,by omega,by omega,by omega,by omega⟩
  have jet : X^21 ∣ eqn 2 0 y z := by
    change X^21 ∣ (0:k⟦X⟧)^2-z*u*v
    simpa using ((A.mul B).mul E).dvd.mpr (by omega : 21≤6+(18+h)+18)
  obtain ⟨r,s,t,i,data⟩ := exists_data 21 0 z u v
  obtain ⟨Az,Bu,Ev,_⟩ := high_orders high data
  obtain rfl : r=6 := Az.unique A
  obtain rfl : s=18+h := Bu.unique B
  obtain rfl : t=18 := Ev.unique E
  have ext := (dispatch (by decide : 0<21) jet data).1.mpr high
  have dig := digits_eq A B E an bn cn sum ez eu ev
  have ok := residue_ok A B E an bn cn sum ez eu ev
  have crit : Criterion (cut 21 y) (cut 21 z) (cut 21 u) (cut 21 v) 6 (18+h) 18 i ↔
      Fits h (c*2) := by
    rw [Criterion,if_pos ext,show 6+(18+h)+18-2*21=h by omega,ok]
    simp only [map_mul,cv,constantCoeff_C,map_one,one_mul]
  have last : Last 21 6 (18+h) 18 i=42+h := by rw [Last,if_pos ext];omega
  refine ⟨i,data,ext,?_,crit,last,?_⟩
  · simpa only [cv,constantCoeff_C,map_one] using dig
  rw [←crit,←last]
  exact (complete (by decide : 0<21) jet data).2

end
end DFour.EvenSplit

namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

open Dispatch (Len Exponents)
open Dispatch (Digit ResidueOK digit_iff residue_ok)
open Profile (Fits)
variable {d : ℕ}

def SignedD8 (k : Type*) [Field k] : Prop :=
  let z := (X:k⟦X⟧)^6
  Arc 2 21 0 (sample 2 2) z ∧
  (¬ Arc 2 21 0 (sample 2 (-2)) z ∧ ∀ M, At 2 21 M 0 (sample 2 (-2)) z ↔ M≤44) ∧
  (¬ Arc 2 21 0 (sample 1 2) z ∧ ∀ M, At 2 21 M 0 (sample 1 2) z ↔ M≤43)

theorem signed_test (k : Type*) [Field k] [NeZero (2:k)]
    (ns : ∀ r : k, r^2≠ -2*2) : SignedD8 k := by
  have t := NeZero.ne (2:k)
  obtain ⟨_,_,_,_,_,_,good⟩ := fixture (by decide : 0<2) le_rfl 2 t
  obtain ⟨_,_,_,_,_,_,bad⟩ := fixture (by decide : 0<2) le_rfl (-2) (neg_ne_zero.mpr t)
  obtain ⟨_,_,_,_,_,_,odd⟩ := fixture (by decide : 0<1) (by decide) 2 t
  have ng : ¬Fits 2 ((-2:k)*2) := by
    rintro ⟨_,_,p,h⟩
    exact ns p h
  have og : ¬Fits 1 ((2:k)*2) := by
    rintro ⟨p,h,_⟩
    omega
  refine ⟨good.1.mpr ⟨1,rfl,2,sq _⟩,
    ⟨mt bad.1.mp ng,fun m => ?_⟩,⟨mt odd.1.mp og,fun m => ?_⟩⟩
  · rw [bad.2,or_iff_left ng]
  rw [odd.2,or_iff_left og]

theorem rational_test : SignedD8 ℚ := by
  apply signed_test
  intro r hr
  exact (not_lt_of_ge (sq_nonneg r)) (by rw [hr];norm_num)

theorem mod_three_test : SignedD8 (ZMod 3) := by
  letI : NeZero (2:ZMod 3) := ⟨by decide⟩
  apply signed_test
  decide

end
end DFour.EvenSplit


#print axioms DFour.EvenSplit.fixture
#print axioms DFour.EvenSplit.signed_test
#print axioms DFour.EvenSplit.rational_test
#print axioms DFour.EvenSplit.mod_three_test
