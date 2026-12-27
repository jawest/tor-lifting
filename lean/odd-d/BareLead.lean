import OddGeometry
namespace DFour.Odd.Bare
noncomputable section
open PowerSeries Orders
variable {K : Type*} [Field K] {a b N R i m : ℕ}
  {x y z B D : K⟦X⟧} {A : K}

def Minus (K : Type*) [Field K] := ∃ u : K, u^2 = -1
def NormSol (A : K) := ∃ u v : K, u^2-A*v^2 = -1
def Parity (N a R : ℕ) := ∃ b, N≤b ∧ a+(b+b)=R+R
def Pass (N a R : ℕ) (A : K) :=
  N≤R ∧ (Minus K ∨ Parity N a R ∧ NormSol A)

theorem parity : Parity N a R ↔ Even a ∧ a+2*N≤2*R := by
  constructor
  · rintro ⟨b,_,e⟩
    exact ⟨⟨R-b,by omega⟩,by omega⟩
  rintro ⟨⟨j,hj⟩,h⟩
  exact ⟨R-j,by omega,by omega⟩

theorem pass_iff :
    Pass N a R A ↔ N≤R ∧ (if Even a ∧ a+2*N≤2*R then NormSol A else Minus K) := by
  unfold Pass
  rw [parity]
  split
  · constructor
    · rintro ⟨p,⟨u,hu⟩|⟨_,v⟩⟩
      · exact ⟨p,u,0,by simpa using hu⟩
      exact ⟨p,v⟩
    exact fun ⟨p,v⟩ => ⟨p,Or.inr ⟨by assumption,v⟩⟩
  simp_all

theorem pow_form (m : ℕ) (z x y : K⟦X⟧) :
    F (m+m+1) x y z = x^2-z*y^2+(z^(m+1))^2 := by
  rw [F,mul_sub,sub_sub_eq_add_sub,←pow_succ',←pow_mul,
    show (m+1)*2=m+m+1+1 by omega]
  ring

theorem dig {f : K⟦X⟧} (h : X^(i+1) ∣ X^i*f) : constantCoeff K f=0 := by
  rw [cancel (DJet.Val.power i),pow_one,X_dvd_iff] at h
  exact h

theorem from_low {u v : K} (nz : A≠0) (nv : v≠0) (tie : u^2-A*v^2=0) :
    NormSol A := by
  have nu : u≠0 := by
    intro h
    apply mul_ne_zero nz (pow_ne_zero 2 nv)
    rw [←sub_eq_zero.mp tie,h,zero_pow (by decide : (2:ℕ)≠0)]
  refine ⟨0,v/u,?_⟩
  rw [div_pow,←mul_div_assoc,←sub_eq_zero.mp tie,div_self (pow_ne_zero _ nu)]
  ring

theorem from_high {u v w : K} (nw : w≠0) (tie : u^2-A*v^2+w^2=0) :
    NormSol A := by
  refine ⟨u/w,v/w,?_⟩
  rw [div_pow,div_pow,←mul_div_assoc,←sub_div,eq_neg_of_add_eq_zero_left tie,
    neg_div,div_self (pow_ne_zero _ nw)]

theorem two_terms (zv : IsUnit B) (xN : X^N ∣ x) (yN : X^N ∣ y)
    (eq : X^(R+R+1) ∣ x^2-X^a*B*y^2+X^(R+R)*D^2)
    (nx : ¬X^R ∣ x) : Pass N a R (constantCoeff K B) := by
  obtain ⟨i,hi,xi⟩ := DJet.truncated nx
  have ni := xi.dvd.mp xN
  have zv' : DJet.Val (X^a*B) a := ⟨B,zv,rfl⟩
  have ex : X^(i+i+1) ∣ X^a*B*y^2-x^2 := by
    rw [show X^a*B*y^2-x^2=X^(R+R)*D^2-(x^2-X^a*B*y^2+X^(R+R)*D^2) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
      (dvd_trans (pow_dvd_pow _ (by omega)) eq)
  have vi : DJet.Val (x^2) (i+i) := by rw [sq];exact xi.mul xi
  have zy := vi.close (by omega : i+i < i+i+1) ex
  have yn : y≠0 := by
    intro h
    have v := (zy.dvd (N:=i+i+1)).mp (by simp [h])
    omega
  obtain ⟨b,yb⟩ := DJet.finite_val yn
  have nb := yb.dvd.mp yN
  have pow : DJet.Val (y^2) (b+b) := by rw [sq];exact yb.mul yb
  have same := (zv'.mul pow).unique zy
  obtain ⟨u,_,xu⟩ := xi
  obtain ⟨v,hv,yv⟩ := yb
  rw [xu,yv,show X^a*B*(X^b*v)^2-(X^i*u)^2 =
    X^(i+i)*(B*v^2-u^2) from by
      conv => rhs; rw [mul_sub]; lhs; rw [←same,pow_add,pow_add]
      rw [pow_add]
      ring] at ex
  have e := dig ex
  rw [map_sub,map_mul,map_pow,map_pow] at e
  exact ⟨by omega,Or.inr ⟨⟨b+(R-i),by omega,by omega⟩,
    from_low (isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp zv))
      (isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp hv)) (by exact sub_eq_zero.mpr (sub_eq_zero.mp e).symm)⟩⟩

end
end DFour.Odd.Bare
#print axioms DFour.Odd.Bare.parity
#print axioms DFour.Odd.Bare.pass_iff
#print axioms DFour.Odd.Bare.pow_form
#print axioms DFour.Odd.Bare.dig
#print axioms DFour.Odd.Bare.from_low
#print axioms DFour.Odd.Bare.from_high
#print axioms DFour.Odd.Bare.two_terms
