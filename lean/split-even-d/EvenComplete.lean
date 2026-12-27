import EvenDispatch

/-! Complete detector for the explicit periodic H1 diagram on split D_(2m).
The exponent m-1 is e+1. No coprimality between that exponent and the
characteristic is used. -/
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

/-- Read in factor order. Each scalar uses the opposite pair between
the other two vertices. -/
def Digits (Z U V : ModT k n) (a b c d : ℕ) (p : k × k × k) : Prop :=
  Digit b c d U V Z p.1 ∧ Digit a c d Z V U p.2.1 ∧ Digit a b d Z U V p.2.2

theorem digits_eq {Z U V : k⟦X⟧}
    (oz : DJet.Val z a) (ou : DJet.Val u b) (ov : DJet.Val v c)
    (an : a<n) (bn : b<n) (cn : c<n) (sum : a+b+c=2*n+d)
    (ez : z=X^a*Z) (eu : u=X^b*U) (ev : v=X^c*V) (p : k × k × k) :
    Digits (cut n z) (cut n u) (cut n v) a b c d p ↔
      p=(constantCoeff k Z,constantCoeff k U,constantCoeff k V) := by
  rw [Digits,digit_iff ou ov oz bn cn an (show b+c+a=2*n+d by omega) ez,
    digit_iff oz ov ou an cn bn (show a+c+b=2*n+d by omega) eu,
    digit_iff oz ou ov an bn cn sum ev]
  simp only [Prod.ext_iff]

theorem digit_equiv {Z U V Z' U' V' : ModT k n}
    (h : U*V=0) (g : Z*V=0) (h' : U'*V'=0) (g' : Z'*V'=0)
    (i : H 0 Z 0 ≃ₗ[ModT k n] H 0 Z' 0)
    (j : H 0 U 0 ≃ₗ[ModT k n] H 0 U' 0)
    (f : ∀ x, j (Dispatch.edge Z U V h g x)=Dispatch.edge Z' U' V' h' g' (i x))
    (bwd : ∀ y, i (Dispatch.edge U Z V g h y)=Dispatch.edge U' Z' V' g' h' (j y))
    (c : k) : Digit a b d Z U V c ↔ Digit a b d Z' U' V' c := by
  constructor
  · rintro ⟨_,_,P,R,e⟩
    exact ⟨h',g',P,Label.transport i j f bwd R,e⟩
  rintro ⟨_,_,P,R,e⟩
  refine ⟨h,g,P,Label.transport i.symm j.symm ?_ ?_ R,e⟩
  · intro x
    apply j.injective
    rw [f,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  · intro y
    apply i.injective
    rw [bwd,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem high_orders (hi : High e n x y z)
    (data : Data n x z (minus e y z) (plus e y z) r s t i) :
    DJet.Val z r ∧ DJet.Val (minus e y z) s ∧ DJet.Val (plus e y z) t ∧
    r<n ∧ s<n ∧ t<n ∧ 2*n≤r+s+t := by
  obtain ⟨hx,hz,hu,hv,h⟩ := hi
  obtain ⟨a,an,A⟩ := DJet.truncated hz
  obtain ⟨b,bn,B⟩ := DJet.truncated hu
  obtain ⟨c,cn,C⟩ := DJet.truncated hv
  have ge := ((A.mul B).mul C).dvd.mp h
  have R := data.1.1.unique (Dispatch.len_iff.mpr (Dispatch.zero_length hx A B C an.le))
  have S := data.1.2.1.unique (Dispatch.len_iff.mpr (Dispatch.zero_length hx B A C bn.le))
  have T := data.1.2.2.unique (Dispatch.len_iff.mpr (Dispatch.zero_length hx C A B cn.le))
  obtain rfl : r=a := by omega
  obtain rfl : s=b := by omega
  obtain rfl : t=c := by omega
  exact ⟨A,B,C,an,bn,cn,by omega⟩

theorem high_unique (hi : High e n x y z)
    (data : Data n x z (minus e y z) (plus e y z) r s t i) :
    ∃! p, Digits (cut n z) (cut n (minus e y z)) (cut n (plus e y z)) r s t (r+s+t-2*n) p := by
  obtain ⟨A,B,C,an,bn,cn,ge⟩ := high_orders hi data
  obtain ⟨Z,iZ,eZ⟩ := A
  obtain ⟨U,iU,eU⟩ := B
  obtain ⟨V,iV,eV⟩ := C
  have h := digits_eq ⟨Z,iZ,eZ⟩ ⟨U,iU,eU⟩ ⟨V,iV,eV⟩ an bn cn
    (by omega : r+s+t=2*n+(r+s+t-2*n)) eZ eU eV
  exact ⟨_,(h _).mpr rfl,fun p => (h p).mp⟩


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

/-- Exact cutoff, with all three coordinates free. -/
def Decides (e n : ℕ) (x y z : k⟦X⟧) (P : Prop) (L : ℕ) :=
  (Arc e n x y z ↔ P) ∧ ∀ M, At e n M x y z ↔ M≤L ∨ P

variable [NeZero (2:k)]

theorem high_geometry {Z U V : k⟦X⟧} (hx : X^n ∣ x)
    (an : a<n) (bn : b<n) (cn : c<n) (sum : a+b+c=2*n+d)
    (ez : z=X^a*Z) (eu : minus e y z=X^b*U) (ev : plus e y z=X^c*V)
    (nz : constantCoeff k (Z*U*V)≠0) :
    Decides e n x y z (Fits d (constantCoeff k (Z*U*V))) (a+b+c) := by
  have need : At e n (a+b+c+1) x y z → Fits d (constantCoeff k (Z*U*V)) := by
    rintro ⟨q,Y,z',_,dy,dz,eq⟩
    have dp := dvd_trans dz (sub_dvd_pow_sub_pow z' z (e+1))
    have du : X^n ∣ minus e Y z'-minus e y z := by
      rw [minus,minus,sub_sub_sub_comm];exact dvd_sub dy dp
    have dv : X^n ∣ plus e Y z'-plus e y z := by
      rw [plus,plus,add_sub_add_comm];exact dvd_add dy dp
    obtain ⟨Z',ez',cz⟩ := Profile.lead_same ez an dz
    obtain ⟨U',eu',cu⟩ := Profile.lead_same eu bn du
    obtain ⟨V',ev',cv⟩ := Profile.lead_same ev cn dv
    have prod : z'*minus e Y z'*plus e Y z'=X^(2*n+d)*(Z'*U'*V') := by
      rw [eu',ev',ez',←sum,pow_add,pow_add];ring
    have val : constantCoeff k (Z'*U'*V')=constantCoeff k (Z*U*V) := by
      simp only [map_mul,cz,cu,cv]
    rw [eqn,prod,sum] at eq
    rw [←val]
    exact Profile.first_coeff (by rw [val];exact nz) eq
  have lift : Fits d (constantCoeff k (Z*U*V)) → Arc e n x y z := by
    rintro ⟨j,hj,p,hp⟩
    obtain ⟨q,_,hq⟩ := DJet.root_series (Z*U*V) (r:=p)
      (by intro g;apply nz;rw [←hp,g];simp) hp
    refine ⟨X^(n+j)*q,y,z,dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) hx,
      by simp,by simp,?_⟩
    rw [eqn,eu,ev,ez,mul_pow,hq,←pow_mul,show (n+j)*2=a+b+c by omega,pow_add,pow_add]
    ring
  have reach (M : ℕ) : Arc e n x y z → At e n M x y z := by
    rintro ⟨q,Y,z',dx,dy,dz,hq⟩
    exact ⟨q,Y,z',dx,dy,dz,by rw [hq];exact dvd_zero _⟩
  refine ⟨⟨need ∘ reach _,lift⟩,fun M => ⟨?_,?_⟩⟩
  · rintro ⟨q,Y,z',dx,dy,dz,hq⟩
    by_cases le : M≤a+b+c
    · exact Or.inl le
    exact Or.inr (need ⟨q,Y,z',dx,dy,dz,dvd_trans (pow_dvd_pow _ (by omega)) hq⟩)
  rintro (le|ok)
  · refine ⟨0,y,z,by simpa using hx,by simp,by simp,?_⟩
    rw [eqn,zero_pow (by decide : (2:ℕ)≠0),zero_sub,dvd_neg,eu,ev,ez]
    apply dvd_trans (pow_dvd_pow _ le)
    rw [pow_add,pow_add]
    exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)) (dvd_mul_right _ _)
  exact reach M (lift ok)

theorem high_decision (hi : High e n x y z)
    (data : Data n x z (minus e y z) (plus e y z) r s t i) :
    Decides e n x y z
      (ResidueOK (cut n z) (cut n (minus e y z)) (cut n (plus e y z)) r s t (r+s+t-2*n))
      (r+s+t) := by
  obtain ⟨A,B,C,an,bn,cn,ge⟩ := high_orders hi data
  obtain ⟨Z,iZ,eZ⟩ := A
  obtain ⟨U,iU,eU⟩ := B
  obtain ⟨V,iV,eV⟩ := C
  have sum : r+s+t=2*n+(r+s+t-2*n) := by omega
  have nz : constantCoeff k (Z*U*V)≠0 := by
    rw [←isUnit_iff_ne_zero,←isUnit_iff_constantCoeff]
    exact (iZ.mul iU).mul iV
  have eq := residue_ok ⟨Z,iZ,eZ⟩ ⟨U,iU,eU⟩ ⟨V,iV,eV⟩ an bn cn sum eZ eU eV
  rw [eq]
  exact high_geometry hi.1 an bn cn sum eZ eU eV nz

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

open scoped Classical

/-- Labeled cut data only. In particular no x visibility flag is read. -/
def Criterion (Y Z U V : ModT k n) (r s t i : ℕ) : Prop :=
  if External n r s t (r+s-i) then ResidueOK Z U V r s t (r+s+t-2*n)
  else n≤max r (max s t) ∨ ¬Dispatch.Center Y Z ∨ 0<r ∧ r+s+t≤2*(r+s-i)

def Last (n r s t i : ℕ) :=
  if External n r s t (r+s-i) then r+s+t else n+(r+s-i)

variable [NeZero (2:k)]

theorem complete (hn : 0<n) (jet : X^n ∣ eqn e x y z)
    (data : Data n x z (minus e y z) (plus e y z) r s t i) :
    (External n r s t (r+s-i) →
      ∃! p, Digits (cut n z) (cut n (minus e y z)) (cut n (plus e y z)) r s t (r+s+t-2*n) p) ∧
    Decides e n x y z
      (Criterion (cut n y) (cut n z) (cut n (minus e y z)) (cut n (plus e y z)) r s t i)
      (Last n r s t i) := by
  obtain ⟨ext,low⟩ := dispatch hn jet data
  refine ⟨fun h => high_unique (ext.mp h) data,?_⟩
  unfold Criterion Last
  by_cases h : External n r s t (r+s-i)
  · rw [if_pos h,if_pos h]
    exact high_decision (ext.mp h) data
  rw [if_neg h,if_neg h]
  exact low h

theorem all_jets (hn : 0<n) (jet : X^n ∣ eqn e x y z) :
    ∃ r s t i, Data n x z (minus e y z) (plus e y z) r s t i ∧
    Decides e n x y z
      (Criterion (cut n y) (cut n z) (cut n (minus e y z)) (cut n (plus e y z)) r s t i)
      (Last n r s t i) := by
  obtain ⟨r,s,t,i,data⟩ := exists_data n x z (minus e y z) (plus e y z)
  exact ⟨r,s,t,i,data,(complete hn jet data).2⟩

end
end DFour.EvenSplit


#print axioms DFour.EvenSplit.digits_eq
#print axioms DFour.EvenSplit.digit_equiv
#print axioms DFour.EvenSplit.high_orders
#print axioms DFour.EvenSplit.high_unique
#print axioms DFour.EvenSplit.high_geometry
#print axioms DFour.EvenSplit.high_decision
#print axioms DFour.EvenSplit.complete
#print axioms DFour.EvenSplit.all_jets
