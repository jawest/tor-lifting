import BareHigh
namespace DFour.Odd.Bare
noncomputable section
open PowerSeries Orders
variable {K : Type*} [Field K] {a b N R m : ℕ}
  {x y z Z B D : K⟦X⟧} {A : K}

theorem unchanged (vis : a<N) (unit : IsUnit B) (ez : z=X^a*B)
    (dz : X^N ∣ Z-z) :
    ∃ D, IsUnit D ∧ Z=X^a*D ∧ constantCoeff K D=constantCoeff K B := by
  obtain ⟨D,hD,eD⟩ := DJet.Val.close (show DJet.Val z a from ⟨B,unit,ez⟩) vis dz
  refine ⟨D,hD,eD,?_⟩
  rw [ez,eD,←mul_sub] at dz
  have eq := dig (i:=a) (dvd_trans (pow_dvd_pow _ vis) dz)
  exact sub_eq_zero.mp (by rwa [map_sub] at eq)

theorem rhs (m a : ℕ) (B : K⟦X⟧) :
    ((X^a*B)^(m+1))^2 =
    X^(a*(m+1)+a*(m+1))*(B^(m+1))^2 := by
  rw [mul_pow,←pow_mul,mul_pow,←pow_mul,Nat.mul_two]

theorem next (vis : a<N) (unit : IsUnit B) (ez : z=X^a*B)
    (hx : X^N ∣ x) (hy : X^N ∣ y)
    (h : At (m+m+1) N (a*(m+1)+a*(m+1)+1) x y z) :
    Pass N a (a*(m+1)) (constantCoeff K B) := by
  obtain ⟨P,Q,W,hp,hq,hw,eq⟩ := h
  obtain ⟨D,u,e,c⟩ := unchanged vis unit ez hw
  rw [pow_form,e,rhs] at eq
  rw [←c]
  exact necessity u (by simpa using dvd_add hp hx) (by simpa using dvd_add hq hy)
    (u.pow _) eq

variable [NeZero (2:K)]

/-- Lift for any chosen unit B, so in particular any tail of z. -/
theorem sufficient (unit : IsUnit B)
    (h : Pass N a (a*(m+1)) (constantCoeff K B)) :
    ∃ P Q, X^N ∣ P ∧ X^N ∣ Q ∧ F (m+m+1) P Q (X^a*B)=0 := by
  obtain ⟨ge,h⟩ := h
  let R := a*(m+1)
  let A := constantCoeff K B
  have nz : A≠0 := isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp unit)
  have td (u : K) : X^N ∣ (X^R*(B^(m+1)*C K u)) :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ ge) _
  rcases h with ⟨u,hu⟩|⟨⟨b,lb,eb⟩,u,v,hv⟩
  · refine ⟨_,0,td u,dvd_zero _,?_⟩
    have e : (C K u)^2= -1 := by rw [←map_pow,hu,map_neg,map_one]
    rw [pow_form,rhs,mul_pow,mul_pow,e,←pow_mul,Nat.mul_two]
    unfold R;ring
  have root : (A^(m+1))^2 = constantCoeff K (B^(m+m+1)*C K A) := by
    rw [map_mul,map_pow,constantCoeff_C,←pow_mul,show (m+1)*2=m+m+1+1 by omega,pow_succ]
  obtain ⟨w,_,ew⟩ := DJet.root_series _ (pow_ne_zero _ nz) root
  have norm : (C K u)^2-C K A*(C K v)^2= -1 := by
    simpa only [map_sub,map_mul,map_neg,map_one,map_pow] using congrArg (C K) hv
  refine ⟨_,X^b*(w*C K v),td u,dvd_mul_of_dvd_left (pow_dvd_pow _ lb) _,?_⟩
  have ey : X^a*B*(X^b*(w*C K v))^2 =
      X^(R+R)*(B^(m+1))^2*(C K A*(C K v)^2) := by
    rw [mul_pow,mul_pow,ew,←pow_mul,Nat.mul_two,show R+R=a+(b+b) from eb.symm,
      pow_add _ a,←pow_mul,show (m+1)*2=m+m+1+1 by omega,pow_succ _ (m+m+1)]
    ring
  rw [pow_form,rhs,ey,mul_pow,mul_pow,←pow_mul,Nat.mul_two]
  change X^(R+R)*((B^(m+1))^2*(C K u)^2)-
    X^(R+R)*(B^(m+1))^2*(C K A*(C K v)^2)+X^(R+R)*(B^(m+1))^2=0
  linear_combination X^(R+R)*(B^(m+1))^2*norm

theorem decision (m : ℕ) (vis : a<N) (unit : IsUnit B) (ez : z=X^a*B)
    (hx : X^N ∣ x) (hy : X^N ∣ y) :
    Decides (m+m+1) N x y z (Pass N a (a*(m+1)) (constantCoeff K B))
      (a*(m+1)+a*(m+1)) := by
  have arc : Pass N a (a*(m+1)) (constantCoeff K B) → Arc (m+m+1) N x y z := by
    intro h
    obtain ⟨P,Q,hp,hq,e⟩ := sufficient unit h
    exact ⟨P,Q,z,dvd_sub hp hx,dvd_sub hq hy,by simp,by rwa [ez]⟩
  have toAt (d : ℕ) : Arc (m+m+1) N x y z → At (m+m+1) N d x y z := by
    rintro ⟨P,Q,W,p,q,w,e⟩
    exact ⟨P,Q,W,p,q,w,by rw [e];exact dvd_zero _⟩
  refine ⟨⟨fun h => next vis unit ez hx hy (toAt _ h),arc⟩,fun d => ⟨?_,?_⟩⟩
  · intro h
    by_cases g : d≤a*(m+1)+a*(m+1)
    · exact Or.inl g
    obtain ⟨P,Q,W,p,q,w,e⟩ := h
    exact Or.inr (next vis unit ez hx hy
      ⟨P,Q,W,p,q,w,dvd_trans (pow_dvd_pow _ (by omega)) e⟩)
  rintro (le|p)
  · refine ⟨0,0,z,by simpa using hx,by simpa using hy,by simp,?_⟩
    rw [pow_form,ez,rhs]
    simpa using dvd_mul_of_dvd_left (pow_dvd_pow (X:K⟦X⟧) le) ((B^(m+1))^2)
  exact toAt _ (arc p)

end
end DFour.Odd.Bare
#print axioms DFour.Odd.Bare.unchanged
#print axioms DFour.Odd.Bare.rhs
#print axioms DFour.Odd.Bare.next
#print axioms DFour.Odd.Bare.sufficient
#print axioms DFour.Odd.Bare.decision
