import BareLead
namespace DFour.Odd.Bare
noncomputable section
open PowerSeries Orders
variable {K : Type*} [Field K] {a b N R i m : ℕ}
  {x y z B D : K⟦X⟧} {A : K}

theorem must_high (xN : X^N ∣ x) (yN : X^N ∣ y) (hd : IsUnit D)
    (eq : X^(R+R+1) ∣ x^2-X^a*B*y^2+X^(R+R)*D^2) : N≤R := by
  by_contra bad
  have d : X^(R+R+1) ∣ x^2-X^a*B*y^2 := by
    rw [sq,sq]
    apply dvd_sub
    · apply dvd_trans (pow_dvd_pow _ (by omega : R+R+1≤N+N))
      rw [pow_add];exact mul_dvd_mul xN xN
    apply dvd_mul_of_dvd_right
    apply dvd_trans (pow_dvd_pow _ (by omega : R+R+1≤N+N))
    rw [pow_add];exact mul_dvd_mul yN yN
  have c := ((DJet.Val.power (k:=K) (R+R)).dvd (N:=R+R+1)).mp
    (DJet.drop_unit (hd.pow 2) (by simpa using dvd_sub eq d))
  omega

theorem necessity (zv : IsUnit B) (xN : X^N ∣ x) (yN : X^N ∣ y)
    (hd : IsUnit D) (eq : X^(R+R+1) ∣ x^2-X^a*B*y^2+X^(R+R)*D^2) :
    Pass N a R (constantCoeff K B) := by
  by_cases hx : X^R ∣ x
  case neg => exact two_terms zv xN yN eq hx
  refine ⟨must_high xN yN hd eq,?_⟩
  obtain ⟨u,rfl⟩ := hx
  rw [mul_pow,←pow_mul,Nat.mul_two] at eq
  have nd := isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp hd)
  by_cases late : X^(R+R+1) ∣ X^a*B*y^2
  · have e : X^(R+R+1) ∣ X^(R+R)*(u^2+D^2) := by
      rw [show X^(R+R)*(u^2+D^2)=
        (X^(R+R)*u^2-X^a*B*y^2+X^(R+R)*D^2)+X^a*B*y^2 by ring]
      exact dvd_add eq late
    have p := dig e
    rw [map_add,map_pow,map_pow] at p
    exact Or.inl ⟨constantCoeff K u / constantCoeff K D,by
      rw [div_pow,eq_neg_of_add_eq_zero_left p,neg_div,div_self (pow_ne_zero _ nd)]⟩
  have yn : y≠0 := by intro h;exact late (by simp [h])
  obtain ⟨b,yb⟩ := DJet.finite_val yn
  have nb := yb.dvd.mp yN
  have zv' : DJet.Val (X^a*B) a := ⟨B,zv,rfl⟩
  have y2 : DJet.Val (y^2) (b+b) := by rw [sq];exact yb.mul yb
  have lt := mt (zv'.mul y2).dvd.mpr late
  have ge : R+R≤a+(b+b) := by
    apply (zv'.mul y2).dvd.mp
    rw [show X^a*B*y^2=X^(R+R)*(u^2+D^2)-
        (X^(R+R)*u^2-X^a*B*y^2+X^(R+R)*D^2) by ring]
    exact dvd_sub (dvd_mul_right _ _) (dvd_trans (pow_dvd_pow _ (by omega)) eq)
  have same : a+(b+b)=R+R := by omega
  obtain ⟨v,_,hv⟩ := yb
  rw [hv,show X^a*B*(X^b*v)^2=X^(R+R)*(B*v^2) by rw [←same,pow_add,pow_add];ring,
    ←mul_sub,←mul_add] at eq
  have e := dig eq
  rw [map_add,map_sub,map_pow,map_mul,map_pow,map_pow] at e
  exact Or.inr ⟨⟨b,nb,same⟩,from_high nd e⟩

end
end DFour.Odd.Bare
#print axioms DFour.Odd.Bare.must_high
#print axioms DFour.Odd.Bare.necessity
