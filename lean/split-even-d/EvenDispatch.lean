import EvenVisible

/-! Single-arrow dispatch for the split even D equation. The leading-square
    branch is recognized but its square-class test is left external. -/
namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

open Dispatch (Len Exponents)

theorem from_zero (hx : X^n ∣ x) (jet : X^n ∣ x^2-u*v*w)
    (oa : Boundary.Ord n u a) (ob : Boundary.Ord n v b) (oc : Boundary.Ord n w c)
    (data : Data n x u v w r s t i) :
    let j := min n (a+b+c-n)
    n≤a+b+c ∧ r=min a j ∧ s=min b j ∧ t=min c j ∧
    j≤r+s-i ∧ (j<n → r+s-i=j) := by
  obtain ⟨U,ou,an,eu⟩ := oa
  obtain ⟨V,ov,bn,ev⟩ := ob
  obtain ⟨W,ow,cn,ew⟩ := oc
  have ex : cut n x=cut n (X^n) := by rw [(null_iff _).mpr hx,(null_iff _).mpr (dvd_refl _)]
  have low : n≤a+b+c := by
    rw [←null_iff,map_sub,map_pow,map_mul,map_mul,eu,ev,ew,(null_iff _).mpr hx,
      zero_pow (by decide : (2:ℕ)≠0),zero_sub,neg_eq_zero,←map_mul,←map_mul,null_iff] at jet
    exact ((ou.mul ov).mul ow).dvd.mp jet
  unfold Data ImageTest at data
  rw [ex,eu,ev,ew] at data
  change Data n (X^n) U V W r s t i at data
  let j := min n (a+b+c-n)
  have er : r=min a j := (data.1.1.unique (Dispatch.len_iff.mpr
    (Dispatch.zero_length (dvd_refl _) ou ov ow an))).trans (by unfold j;omega)
  have es : s=min b j := (data.1.2.1.unique (Dispatch.len_iff.mpr
    (Dispatch.zero_length (dvd_refl _) ov ou ow bn))).trans (by unfold j;omega)
  have et : t=min c j := (data.1.2.2.unique (Dispatch.len_iff.mpr
    (Dispatch.zero_length (dvd_refl _) ow ou ov cn))).trans (by unfold j;omega)
  have jn : j≤n := min_le_left _ _
  have small : n+j≤a+b+c := by unfold j;omega
  have near : X^(n+j) ∣ AllVisible.residual (X^n) U V W := by
    unfold AllVisible.residual
    rw [sq,←pow_add]
    exact dvd_sub (pow_dvd_pow _ (by omega)) (((ou.mul ov).mul ow).dvd.mpr small)
  have upper : j+i≤r+s := by
    obtain ⟨⟨hr,hs,_⟩,test⟩ := data
    by_cases high : max a b≤j
    · have kill := (level (DJet.Val.power n) ou ov le_rfl high jn (by omega : j≤a+b)
        (dvd_trans (pow_dvd_pow _ (by omega : n+max a b≤n+j)) near)).mpr near
      have := (test _).mp kill
      omega
    have ir : i≤r := by
      apply (test _).mp
      intro p; rw [←map_smul,(hr r).mpr le_rfl p,map_zero]
    have is' : i≤s := by
      apply (test _).mp
      intro p
      exact (hs s).mpr le_rfl _
    omega
  refine ⟨low,er,es,et,show j≤r+s-i by omega,?_⟩
  intro lt
  change j<n at lt
  have jj : n+j=a+b+c := by unfold j at *;omega
  have v : DJet.Val (AllVisible.residual (X^n) U V W) (n+j) := by
    unfold AllVisible.residual
    have q := mismatch (DJet.Val.power n) ((ou.mul ov).mul ow) (by omega)
    rwa [min_eq_right (by omega : a+b+c≤n+n),←jj] at q
  have floor := image_lower (DJet.Val.power n) v jn (ou.dvd.mpr (by omega : r≤a))
    (ov.dvd.mpr (by omega : s≤b)) (by omega) (by omega) ((data.2 i).mpr le_rfl)
  exact show r+s-i=j by omega


end
end DFour.EvenSplit

namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

open Dispatch (Len Exponents)

def recover (n r s t : ℕ) := max (r+s+t) (n+max r (max s t))

theorem recovery (hx : X^n ∣ x) (jet : X^n ∣ x^2-u*v*w)
    (oa : Boundary.Ord n u a) (ob : Boundary.Ord n v b) (oc : Boundary.Ord n w c)
    (data : Data n x u v w r s t i) :
    r=min a (a+b+c-n) ∧ s=min b (a+b+c-n) ∧ t=min c (a+b+c-n) ∧
    recover n r s t = a+b+c := by
  obtain ⟨lo,er,es,et,_⟩ := from_zero hx jet oa ob oc data
  have an := oa.le
  have bn := ob.le
  have cn := oc.le
  have R : r=min a (a+b+c-n) := by omega
  have S : s=min b (a+b+c-n) := by omega
  have T : t=min c (a+b+c-n) := by omega
  exact ⟨R,S,T,by rw [R,S,T];exact Dispatch.reconstruct lo⟩

theorem early (hx : X^n ∣ x) (oa : Boundary.Ord n z a)
    (ob : Boundary.Ord n (minus e y z) b) (oc : Boundary.Ord n (plus e y z) c)
    (an : a<n) (bn : b<n) (cn : c<n) (h : a+b+c<n+n) :
    ¬ Arc e n x y z ∧ ∀ m, At e n m x y z ↔ m≤a+b+c := by
  have test (m : ℕ) : At e n m x y z ↔ m≤a+b+c := by
    constructor
    · rintro ⟨q,Y,Z,dq,dy,dz,hi⟩
      have d : X^n ∣ q := by simpa using dvd_add dq hx
      have dt := dvd_trans dz (sub_dvd_pow_sub_pow Z z (e+1))
      have du : X^n ∣ minus e Y Z-minus e y z := by
        rw [minus,minus,sub_sub_sub_comm];exact dvd_sub dy dt
      have dv : X^n ∣ plus e Y Z-plus e y z := by
        rw [plus,plus,add_sub_add_comm];exact dvd_add dy dt
      have v := ((oa.close an dz).mul (ob.close bn du)).mul (oc.close cn dv)
      have sqr : X^(n+n) ∣ q^2 := by rw [pow_add,sq];exact mul_dvd_mul d d
      have p := dvd_sub (dvd_trans (pow_dvd_pow _ (min_le_left (n+n) m)) sqr)
        (dvd_trans (pow_dvd_pow _ (min_le_right (n+n) m)) hi)
      rw [eqn,sub_sub_cancel,v.dvd] at p
      omega
    intro le
    refine ⟨0,y,z,by simpa using hx,by simp,by simp,?_⟩
    have v := ((oa.close an (w:=z) (by simp)).mul (ob.close bn (w:=minus e y z)
      (by simp))).mul (oc.close cn (w:=plus e y z) (by simp))
    simpa [eqn] using v.dvd.mpr le
  refine ⟨?_,test⟩
  rintro ⟨q,Y,Z,dx,dy,dz,E⟩
  exact (not_le_of_gt h) ((test (n+n)).mp ⟨q,Y,Z,dx,dy,dz,by rw [E];exact dvd_zero _⟩)

theorem hide (hx : X^n ∣ x)
    (hidden : X^n ∣ z ∨ X^n ∣ minus e y z ∨ X^n ∣ plus e y z) :
    Arc e n x y z := by
  rcases hidden with h|h|h
  · exact ⟨0,y,0,by simpa using hx,by simp,by simpa using h,by simp [eqn]⟩
  · exact ⟨0,z^(e+1),z,by simpa using hx,by rw [←neg_sub,dvd_neg];exact h,
      by simp,by simp [eqn,minus]⟩
  exact ⟨0,-z^(e+1),z,by simpa using hx,by
    rw [show -z^(e+1)-y= -(plus e y z) by unfold plus;ring,dvd_neg];exact h,
    by simp,by simp [eqn,plus]⟩

end
end DFour.EvenSplit

namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

open Dispatch (Len Exponents)

/-- Only this branch requires a separate square-class calculation. -/
def External (n r s t d : ℕ) :=
  max r (max s t)<n ∧ n+n≤r+s+t ∧ n≤d

def High (e n : ℕ) (x y z : k⟦X⟧) :=
  X^n ∣ x ∧ ¬ X^n ∣ z ∧ ¬ X^n ∣ minus e y z ∧ ¬ X^n ∣ plus e y z ∧
    X^(n+n) ∣ z*minus e y z*plus e y z

def Pass (n : ℕ) (y z : k⟦X⟧) (r s t d : ℕ) :=
  n≤max r (max s t) ∨ ¬Dispatch.Center (cut n y) (cut n z) ∨ 0<r ∧ r+s+t≤2*d

def Rule (e n : ℕ) (x y z : k⟦X⟧) (r s t d : ℕ) :=
  (External n r s t d ↔ High e n x y z) ∧
  (¬External n r s t d →
    (Arc e n x y z ↔ Pass n y z r s t d) ∧
    ∀ m, At e n m x y z ↔ m≤n+d ∨ Pass n y z r s t d)

theorem invisible_pass (hx : X^n ∣ x) (oa : Boundary.Ord n z a)
    (ob : Boundary.Ord n (minus e y z) b) (oc : Boundary.Ord n (plus e y z) c)
    (hidden : n≤a ∨ n≤b ∨ n≤c)
    (dec : ¬External n r s t j) (pass : Pass n y z r s t j) : Rule e n x y z r s t j := by
  have lift := hide hx (e:=e) (y:=y) (z:=z) (by
    rwa [oa.dvd le_rfl,ob.dvd le_rfl,oc.dvd le_rfl])
  have h : ¬High e n x y z := by
    rw [High,oa.dvd le_rfl,ob.dvd le_rfl,oc.dvd le_rfl]
    tauto
  refine ⟨iff_of_false dec h,fun _ => ⟨iff_of_true lift pass,fun m => ?_⟩⟩
  obtain ⟨q,Y,Z,dx,dy,dz,u⟩ := lift
  exact iff_of_true ⟨q,Y,Z,dx,dy,dz,by rw [u];exact dvd_zero _⟩ (Or.inr pass)

variable [NeZero (2:k)]

theorem invisible_rule (hn : 0<n) (hx : X^n ∣ x) (oa : Boundary.Ord n z a)
    (ob : Boundary.Ord n (minus e y z) b) (oc : Boundary.Ord n (plus e y z) c)
    (lo : n≤a+b+c)
    (er : r=min a (a+b+c-n)) (es : s=min b (a+b+c-n)) (et : t=min c (a+b+c-n))
    (d : min n j=min n (a+b+c-n)) : Rule e n x y z r s t j := by
  have an := oa.le
  have bn := ob.le
  have cn := oc.le
  by_cases cutout : n≤a ∨ n≤b ∨ n≤c
  · have dec : ¬External n r s t j := by unfold External;omega
    apply invisible_pass hx oa ob oc cutout dec
    unfold Pass
    by_cases cen : Dispatch.Center (cut n y) (cut n z)
    · have dz := cen.2
      have du := cen.1
      rw [mod_div (DJet.Val.power 1) hn] at dz du
      have dzq : X^1 ∣ z^(e+1) := dvd_trans dz (dvd_pow_self _ (Nat.succ_ne_zero e))
      have pa := (oa.dvd hn).mp dz
      have pb := (ob.dvd hn).mp (dvd_sub du dzq)
      have pc := (oc.dvd hn).mp (dvd_add du dzq)
      omega
    exact Or.inr (Or.inl cen)
  obtain ⟨al,bl,cl⟩ : a<n ∧ b<n ∧ c<n := by omega
  have A := oa.close al (w:=z) (by simp)
  have B := ob.close bl (w:=minus e y z) (by simp)
  have C := oc.close cl (w:=plus e y z) (by simp)
  have ext : External n r s t j ↔ High e n x y z := by
    rw [High,oa.dvd le_rfl,ob.dvd le_rfl,oc.dvd le_rfl,((A.mul B).mul C).dvd,
      and_iff_right hx,External]
    omega
  refine ⟨ext,fun out => ?_⟩
  have lt : a+b+c<n+n := by unfold External at out;omega
  have jj : n+j=a+b+c := by omega
  have pos := pair_positive A B C (by omega) (by omega) (by omega)
  have reject : ¬Pass n y z r s t j := by
    rw [Pass,center hn A B C]
    rintro (g|g|g)
    · omega
    · exact g pos
    have aux := sum_bad (l:=n) (a:=a) (b:=b) (c:=c)
      (by unfold capDepth;omega : j<capDepth n a b c) (by omega)
      pos.1 pos.2.1 pos.2.2 (by omega)
    omega
  obtain ⟨no,reach⟩ := early hx oa ob oc al bl cl lt
  exact ⟨iff_of_false no reject,fun m => by rw [reach,jj,or_iff_left reject]⟩

end
end DFour.EvenSplit

namespace DFour.EvenSplit
noncomputable section
open PowerSeries Orders AllVisible
open Six (Data exists_data patch capDepth adjust_prod length_at image_upper image_lower sum_good sum_bad Accept)
variable {e : ℕ}
variable {k : Type*} [Field k] {n a b c l r s i j m t : ℕ} {x y z u v w : k⟦X⟧}

open Dispatch (Len Exponents)

variable [NeZero (2:k)]

/-- In the invisible-x sector the three numbers alone give the decision
    outside the square branch, using the center label but no arrow. -/
theorem endpoints (hn : 0<n) (hx : X^n ∣ x) (jet : X^n ∣ eqn e x y z)
    (ex : Exponents (cut n x) (cut n z) (cut n (minus e y z)) (cut n (plus e y z)) r s t) :
    Rule e n x y z r s t (recover n r s t-n) := by
  obtain ⟨r',s',t',i,data⟩ := exists_data n x z (minus e y z) (plus e y z)
  obtain rfl := data.1.1.unique ex.1
  obtain rfl := data.1.2.1.unique ex.2.1
  obtain rfl := data.1.2.2.unique ex.2.2
  obtain ⟨a,A⟩ := Boundary.exists_ord n z
  obtain ⟨b,B⟩ := Boundary.exists_ord n (minus e y z)
  obtain ⟨c,C⟩ := Boundary.exists_ord n (plus e y z)
  obtain ⟨er,es,et,eq⟩ := recovery hx jet A B C data
  have lo := (from_zero hx jet A B C data).1
  exact invisible_rule hn hx A B C lo er es et (by rw [eq])

omit [NeZero (2:k)] in
/-- In the visible-x sector, large endpoint sum and large arrow
    depth cannot occur together. -/
theorem small (visible : ¬ X^n ∣ x)
    (jet : X^n ∣ eqn e x y z) (dta : Data n x z (minus e y z) (plus e y z) r s t i) :
    max r (max s t)<n ∧ ¬ External n r s t (r+s-i) := by
  obtain ⟨l,ln,ox⟩ := DJet.truncated visible
  obtain ⟨Y,Z,a,b,c,ey,ez,oz,ou,ov⟩ := reps (e:=e) n y z
  have eu : cut n (minus e y z)=cut n (minus e Y Z) := by
    simp only [minus,map_sub,map_pow,ey,ez]
  have ev : cut n (plus e y z)=cut n (plus e Y Z) := by
    simp only [plus,map_add,map_pow,ey,ez]
  have eg : cut n (eqn e x y z)=cut n (eqn e x Y Z) := by
    simp only [eqn,map_sub,map_mul,ez,eu,ev]
  rw [←null_iff,eg,null_iff] at jet
  unfold Data ImageTest at dta
  rw [ez,eu,ev] at dta

  change Data n x Z (minus e Y Z) (plus e Y Z) r s t i at dta
  let m := capDepth l a b c
  have ml : m≤l := min_le_left _ _
  unfold External
  by_cases g : X^(n+m) ∣ eqn e x Y Z
  · obtain ⟨er,es,et,_⟩ := lengths ox ln oz ou ov dta (j:=m) le_rfl g (Or.inl rfl)
    obtain ⟨matchl,high⟩ := near_bound ox ln oz ou ov g
    have sum := sum_good (show m=capDepth l a b c from rfl) matchl high
    omega
  obtain ⟨h,hm,v⟩ := DJet.truncated g
  have nh := v.dvd.mp jet
  let j := h-n
  have val : DJet.Val (eqn e x Y Z) (n+j) := by rwa [show n+j=h by unfold j;omega]
  have jm : j<m := by unfold j;omega
  have jl := jm.trans_le ml
  obtain ⟨er,es,et,_⟩ := lengths ox ln oz ou ov dta jm.le (val.dvd.mpr le_rfl) (Or.inr val)
  have bound := image_lower ox val jl.le (oz.dvd.mpr (by omega : r≤a))
    (ou.dvd.mpr (by omega : s≤b)) (by omega) (by omega) ((dta.2 i).mpr le_rfl)
  omega

/-- No x-visibility input. Use the fixed arrow z -> y-z^(e+1). -/
theorem dispatch (hn : 0<n) (jet : X^n ∣ eqn e x y z)
    (data : Data n x z (minus e y z) (plus e y z) r s t i) :
    Rule e n x y z r s t (r+s-i) := by
  by_cases hx : X^n ∣ x
  · obtain ⟨a,A⟩ := Boundary.exists_ord n z
    obtain ⟨b,B⟩ := Boundary.exists_ord n (minus e y z)
    obtain ⟨c,C⟩ := Boundary.exists_ord n (plus e y z)
    obtain ⟨er,es,et,_⟩ := recovery hx jet A B C data
    obtain ⟨lo,_,_,_,lb,ub⟩ := from_zero hx jet A B C data
    exact invisible_rule hn hx A B C lo er es et (by omega)
  obtain ⟨mx,ext⟩ := small hx jet data
  have no : ¬High e n x y z := fun h => hx h.1
  refine ⟨iff_of_false ext no,fun _ => ?_⟩
  simpa only [Pass,or_iff_right (not_le_of_gt mx),Answer,Accept] using detector hx jet data

end
end DFour.EvenSplit


#print axioms DFour.EvenSplit.from_zero
#print axioms DFour.EvenSplit.recovery
#print axioms DFour.EvenSplit.early
#print axioms DFour.EvenSplit.hide
#print axioms DFour.EvenSplit.invisible_pass
#print axioms DFour.EvenSplit.invisible_rule
#print axioms DFour.EvenSplit.endpoints
#print axioms DFour.EvenSplit.small
#print axioms DFour.EvenSplit.dispatch
