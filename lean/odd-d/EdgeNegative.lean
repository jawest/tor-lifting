import EdgeDigits
import EdgeUnequal
namespace DFour.Odd.Edge
noncomputable section
open PowerSeries Orders Shift
variable {K : Type*} [Field K] {n l m q e a b : ℕ} {A U x y z D E W : K⟦X⟧}
theorem geometry (big : q+q≤l) (hl : l=(m+m)*q) (hn : n+e=l+q+q) (eq : e<q) (hA : IsUnit A) (hU : IsUnit U) :
    let z := X^(q+q)*A
    let y := X^(l+q)*U
    Wide.Tie (m+m+1) n (q+q) (l+q) y z ∧
    z*(y^2-z^(m+m+1))=X^(2*(l+q+q))*(A*(U^2-A^(m+m+1))) ∧
    z^m=X^l*A^m := by
  intro z y
  have rel : (q+q)*(m+m+1)=l+q+(l+q) := by rw [hl];ring
  have sub : y^2-z^(m+m+1)=X^(l+q+(l+q))*(U^2-A^(m+m+1)) := by
    unfold y z
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,rel,Nat.mul_two,←mul_sub]
  refine ⟨⟨⟨A,hA,rfl⟩,⟨U,hU,rfl⟩,rel,by omega,by omega⟩,?_,?_⟩
  · rw [sub,show 2*(l+q+q)=(q+q)+(l+q+(l+q)) by omega,pow_add _ (q+q)]
    unfold z;ring
  unfold z;rw [mul_pow,←pow_mul,show (q+q)*m=l by rw [hl];ring]


theorem combine (hA : X^a ∣ A-D) (hU : X^a ∣ U-E) (j : ℕ) :
    X^a ∣ A*(U^2-A^j)-D*(E^2-D^j) := by
  rw [←null_iff,map_sub,sub_eq_zero] at hA hU
  rw [←null_iff,map_sub,map_mul,map_mul,map_sub,map_sub,map_pow,map_pow,map_pow,map_pow,hA,hU,sub_self]

variable [NeZero (2:K)]
def Output (j n d h : ℕ) (x y z W : K⟦X⟧) :=
  (X^d ∣ W ∧ Arc j n x y z) ∨
  ∃ i < d, ∃ B : K⟦X⟧, IsUnit B ∧ W=X^i*B ∧
    Decides j n x y z (Profile.Fits i (constantCoeff K B)) (h+i)

theorem readout (big : q+q≤l) (hl : l=(m+m)*q) (hn : n+e=l+q+q) (eq : e<q)
    (hx : X^n ∣ x) (hA : IsUnit A) (hU : IsUnit U)
    (hw : X^(q-e) ∣ A*(U^2-A^(m+m+1))-W) :
    Output (m+m+1) n (q-e) (2*(l+q+q)) x (X^(l+q)*U) (X^(q+q)*A) W := by
  obtain ⟨ht,prod,_⟩ := geometry big hl hn eq hA hU
  by_cases dv : X^(q-e) ∣ W
  · refine Or.inl ⟨dv,Wide.full_cancel hx ht ?_⟩
    rw [prod,show q+q+(n+(l+q))=2*(l+q+q)+(q-e) by omega,pow_add]
    exact mul_dvd_mul (dvd_refl _) (by simpa using dvd_add hw dv)
  obtain ⟨i,hi,B,hB,hw'⟩ := DJet.truncated dv
  obtain ⟨u,hu⟩ := hw
  let L := B+X^(q-e-i)*u
  have cc : constantCoeff K L=constantCoeff K B := by
    simp [L,zero_pow (show q-e-i≠0 by omega)]
  have unit : IsUnit L := by rwa [isUnit_iff_constantCoeff,cc,←isUnit_iff_constantCoeff]
  have he : A*(U^2-A^(m+m+1))=X^i*L := by
    unfold L
    rw [mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le hi.le,←hw',←hu]
    ring
  rw [he,←mul_assoc,←pow_add] at prod
  have test := Wide.finite_cancel hx ht (by omega : 2*(l+q+q)+i<q+q+(n+(l+q))) prod unit
  have fits : Profile.Fits (2*(l+q+q)+i-2*n) (constantCoeff K B) ↔ Profile.Fits i (constantCoeff K B) := by
    constructor
    · rintro ⟨r,hr,v,hv⟩
      exact ⟨r-e,by omega,v,hv⟩
    rintro ⟨r,hr,v,hv⟩
    exact ⟨r+e,by omega,v,hv⟩
  rw [cc,and_iff_right (by omega : 2*n≤2*(l+q+q)+i),fits] at test
  exact Or.inr ⟨i,hi,B,hB,hw',test⟩

def PairDecision (l q e n m : ℕ) (x y z : K⟦X⟧) :=
  let uy := ShowU n (l-e) (q-e) e y z (z^m)
  let az := ShowZ n (q-e) (q+q) y z (z^m)
  Flat (cut n X) (q+q) (l+q) (l-e) (q-e) (cut n y) (cut n z) (cut n (z^m)) ∧
  (∃ E, uy E) ∧ (∃ D, az D) ∧
  ∀ D E, az D → uy E →
    Output (m+m+1) n (q-e) (2*(l+q+q)) x y z (D*(E^2-D^(m+m+1)))

theorem pair_decision (big : q+q≤l) (hl : l=(m+m)*q) (hn : n+e=l+q+q) (eq : e<q)
    (hx : X^n ∣ x) (hA : IsUnit A) (hU : IsUnit U) :
    PairDecision l q e n m x (X^(l+q)*U) (X^(q+q)*A) := by
  obtain ⟨h,r,s⟩ := negative big hl hn eq hA hU
  refine ⟨h,⟨U,(r _).mpr (by simp)⟩,⟨A,(s _).mpr (by simp)⟩,?_⟩
  intro D E hD hE
  exact readout big hl hn eq hx hA hU
    (combine (dvd_trans (pow_dvd_pow _ (by omega : q-e≤l-q)) ((s _).mp hD)) ((r _).mp hE) _)

end
end DFour.Odd.Edge
#print axioms DFour.Odd.Edge.geometry
#print axioms DFour.Odd.Edge.combine
#print axioms DFour.Odd.Edge.readout
#print axioms DFour.Odd.Edge.pair_decision
