import BareArc
namespace DFour.Odd.Edge
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {n a b H q : ℕ} {x y z A U L : k⟦X⟧}

def Stable (n H q : ℕ) (y z : k⟦X⟧) (c : k) :=
  ∀ Y Z : k⟦X⟧, X^n ∣ Y-y → X^n ∣ Z-z →
    ∃ L : k⟦X⟧, Z*(Y^2-Z^q)=X^H*L ∧ constantCoeff k L=c

theorem stable (va : a<n) (vb : b<n) (hA : IsUnit A) (hU : IsUnit U)
    (ez : z=X^a*A) (ey : y=X^b*U) :
    (b+b<a*q → Stable n (a+(b+b)) q y z (constantCoeff k A * (constantCoeff k U)^2)) ∧
    (a*q<b+b → Stable n (a+a*q) q y z (-(constantCoeff k A * (constantCoeff k A)^q))) := by
  have form (Y Z : k⟦X⟧) (dy : X^n ∣ Y-y) (dz : X^n ∣ Z-z) :
      ∃ D E : k⟦X⟧, constantCoeff k D=constantCoeff k A ∧ constantCoeff k E=constantCoeff k U ∧
        Z*(Y^2-Z^q)=X^(a+(b+b))*(D*E^2)-X^(a+a*q)*(D*D^q) := by
    obtain ⟨D,_,hD,d⟩ := Bare.unchanged va hA ez dz
    obtain ⟨E,_,hE,e⟩ := Bare.unchanged vb hU ey dy
    refine ⟨D,E,d,e,?_⟩
    rw [hD,hE,mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_two,
      pow_add _ a (b+b),pow_add _ a (a*q)]
    ring
  constructor
  · intro lt Y Z dy dz
    obtain ⟨D,E,d,e,eq⟩ := form Y Z dy dz
    refine ⟨D*E^2-X^(a*q-(b+b))*(D*D^q),?_,?_⟩
    · rw [eq,mul_sub,←mul_assoc _ (X^(a*q-(b+b))),←pow_add,show a+(b+b)+(a*q-(b+b))=a+a*q by omega]
    simp [d,e,zero_pow (show a*q-(b+b)≠0 by omega)]
  intro lt Y Z dy dz
  obtain ⟨D,E,d,e,eq⟩ := form Y Z dy dz
  refine ⟨X^(b+b-a*q)*(D*E^2)-D*D^q,?_,?_⟩
  · rw [eq,mul_sub,←mul_assoc _ (X^(b+b-a*q)),←pow_add,show a+a*q+(b+b-a*q)=a+(b+b) by omega]
  simp [d,zero_pow (show b+b-a*q≠0 by omega)]

variable [NeZero (2:k)]
theorem fixed_lead {c : k} (hx : X^n ∣ x) (nz : c≠0) (st : Stable n H q y z c) :
    Decides q n x y z (2*n≤H ∧ Profile.Fits (H-2*n) c) H := by
  obtain ⟨L,eq,cc⟩ := st y z (by simp) (by simp)
  rw [←cc] at nz ⊢
  let P := 2*n≤H ∧ Profile.Fits (H-2*n) (constantCoeff k L)
  have need : At q n (H+1) x y z → P := by
    rintro ⟨Q,Y,Z,dx,dy,dz,o⟩
    obtain ⟨D,eD,cD⟩ := st Y Z dy dz
    have nd : constantCoeff k D≠0 := by rwa [cD,←cc]
    have sqr : X^(H+1) ∣ Q^2-X^H*D := by rwa [F,eD] at o
    have ge : 2*n≤H := by
      by_contra bad
      have v : X^n ∣ Q := by simpa using dvd_add dx hx
      have w : X^(H+1) ∣ Q^2 := by
        apply dvd_trans (pow_dvd_pow _ (by omega : H+1≤n+n))
        rw [pow_add,sq];exact mul_dvd_mul v v
      have high : X^(H+1) ∣ X^H*D := by simpa using dvd_sub w sqr
      have := (DJet.Val.power H (k:=k)).dvd.mp (DJet.drop_unit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr nd)) high)
      omega
    refine ⟨ge,?_⟩
    rw [cc,←cD]
    apply Profile.first_coeff (x:=Q) (N:=n) (d:=H-2*n) nd
    rwa [show 2*n+(H-2*n)=H by omega]
  have lift : P → Arc q n x y z := by
    rintro ⟨ge,j,hj,v,hv⟩
    obtain ⟨R,_,hR⟩ := DJet.root_series L (r:=v)
      (by intro g;apply nz;rw [←hv,g];simp) hv
    refine ⟨X^(n+j)*R,y,z,dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) hx,
      by simp,by simp,?_⟩
    rw [F,eq,mul_pow,hR,←pow_mul,show (n+j)*2=H by omega,sub_self]
  have reach (M : ℕ) : Arc q n x y z → At q n M x y z := by
    rintro ⟨Q,Y,Z,dx,dy,dz,g⟩
    exact ⟨Q,Y,Z,dx,dy,dz,by rw [g];exact dvd_zero _⟩
  refine ⟨⟨need ∘ reach _,lift⟩,fun M => ⟨?_,?_⟩⟩
  · rintro ⟨Q,Y,Z,dx,dy,dz,g⟩
    by_cases le : M≤H
    · exact Or.inl le
    exact Or.inr (need ⟨Q,Y,Z,dx,dy,dz,dvd_trans (pow_dvd_pow _ (by omega)) g⟩)
  rintro (le|ok)
  · refine ⟨0,y,z,by simpa using hx,by simp,by simp,?_⟩
    rw [F,zero_pow (by decide : (2:ℕ)≠0),zero_sub,dvd_neg,eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ le) _
  exact reach M (lift ok)

end
end DFour.Odd.Edge
#print axioms DFour.Odd.Edge.stable
#print axioms DFour.Odd.Edge.fixed_lead
