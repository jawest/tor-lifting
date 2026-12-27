import VisData
import VisRelay
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders Shift
variable {K : Type*} [Field K] {l q s i n : ℕ} {A U W a L x y z u : K⟦X⟧}

def Signal (n l q i : ℕ) (x y z u : K⟦X⟧) :=
  Relay (cut n x) (cut n y) (cut n z) (cut n u) (cut n X) l q i

theorem digits (hi : i≤n) (L : K⟦X⟧) :
    (cut n X)^i ∣ cut n L ↔ X^i ∣ L := by
  rw [←map_pow]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := (show Function.Surjective (cut (k:=K) n) from Ideal.Quotient.mk_surjective) w
    have eq : X^n ∣ L-X^i*v := by rw [←null_iff,map_sub,map_mul,hw,sub_self]
    simpa using dvd_add (dvd_trans (pow_dvd_pow _ hi) eq) (dvd_mul_right (X^i) v)
  exact map_dvd _

theorem scales (ua : IsUnit A) (uu : IsUnit U)
    (hn : l+q+q+s=n) (ql : q≤l) (iq : i≤q) (is' : i≤s)
    (iw : X^i ∣ W) (tie : A*(U^2-A*a^2)-W^2=X^s*L) :
    Signal n l q i (X^l*(X^q)^2*W) (X^l*X^q*U) ((X^q)^2*A) (X^l*a) ↔ X^i ∣ L := by
  have ua' := ua.map (cut n)
  have uu' := uu.map (cut n)
  have h : cut n A*(cut n U^2-cut n A*cut n a^2)-cut n W^2=cut n X^s*cut n L := by
    simpa only [map_sub,map_mul,map_pow] using congrArg (cut n) tie
  obtain ⟨b,B,D,k,j,c,eq⟩ := laws_of ua' uu' h
  obtain ⟨ip,fp,tp⟩ := evaluated ua' uu' hn c
  have ib := (digits (by omega : i≤n) W).mpr iw
  simp only [Signal,map_mul,map_pow]
  rw [relay c ql iq ib (pow_dvd_pow _ is') ip fp tp,←digits (by omega : i≤n),←eq]
  exact ⟨fun d => dvd_mul_of_dvd_right d _,fun d => by
    rw [mul_comm (cut n A)] at d
    obtain ⟨w,hw⟩ := ua'.exists_right_inv
    simpa only [mul_assoc,hw,mul_one] using dvd_mul_of_dvd_left d w⟩

theorem window (ua : IsUnit A) (uu : IsUnit U)
    (hn : l+q+q+s=n) (ql : q≤l) (iq : i≤q) (is' : i≤s)
    (iw : X^i ∣ W) (ex : x=X^l*(X^q)^2*W)
    (ey : y=X^l*X^q*U) (ez : z=(X^q)^2*A) (eu : u=X^l*a)
    (hi : X^(n+(l+q+q)) ∣ x^2-z*(y^2-z*u^2)) :
    Signal n l q i x y z u ↔ X^(n+(l+q+q+i)) ∣ x^2-z*(y^2-z*u^2) := by
  have factor : x^2-z*(y^2-z*u^2) =
      -(X^((l+q+q)+(l+q+q))*(A*(U^2-A*a^2)-W^2)) := by
    rw [ex,ey,ez,eu,pow_add,pow_add,pow_add];ring
  rw [factor,dvd_neg,show n+(l+q+q)=(l+q+q)+(l+q+q)+s by omega,
    cancel (DJet.Val.power _)] at hi
  obtain ⟨L,hl⟩ := hi
  rw [factor,dvd_neg,show n+(l+q+q+i)=(l+q+q)+(l+q+q)+s+i by omega,hl,←mul_assoc,
    ←pow_add,cancel (DJet.Val.power _),ex,ey,ez,eu]
  exact scales ua uu hn ql iq is' iw hl
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.digits
#print axioms DFour.Odd.Vis.scales
#print axioms DFour.Odd.Vis.window
