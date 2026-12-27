import BICorner
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
open PowerSeries Matrix TwoStep
namespace Selected
noncomputable section
variable {k : Type} [Field k] {a b c N M : ℕ}
abbrev Line (k : Type) [Field k] := Matrix (Fin 1) (Fin 2) k⟦X⟧
abbrev Vec (k : Type) [Field k] := Matrix (Fin 2) (Fin 1) k⟦X⟧

theorem leading {v : k⟦X⟧} (lt : a < N) (h : X^N ∣ v-X^a) :
    ∃ u : k⟦X⟧, constantCoeff k u = 1 ∧ v = X^a*u := by
  obtain ⟨q,r⟩ := h
  refine ⟨1+X^(N-a)*q,by simp [zero_pow (show N-a≠0 by omega)],?_⟩
  rw [mul_add,mul_one,←mul_assoc,←pow_add,Nat.add_sub_of_le lt.le]
  exact sub_eq_iff_eq_add'.mp r

/-- The missing fourth product need not vanish, but three required
products force it after multiplication by the two inner pivot entries. -/
theorem hidden (F G : Line k) (U V : Vec k)
    (fa : X^M ∣ (F*U) 0 0) (ga : X^M ∣ (G*U) 0 0) (fb : X^M ∣ (F*V) 0 0) :
    X^M ∣ F 0 0 * U 1 0 * (G*V) 0 0 := by
  have E : F 0 0 * U 1 0 * (G*V) 0 0 =
      (F 0 0 * V 1 0) * (G*U) 0 0 + (G 0 0 * U 1 0) * (F*V) 0 0 -
      (G 0 0 * V 1 0) * (F*U) 0 0 := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [E]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_right ga _) (dvd_mul_of_dvd_right fb _))
    (dvd_mul_of_dvd_right fa _)

theorem obstruction {F G : Line k} {U V : Vec k}
    (ha : a<N) (hb : b<N) (hc : c<N)
    (f0 : F 0 0 = X^a) (u1 : U 1 0 = X^b) (z : (G*V) 0 0 = -X^c)
    (lift : Corner N F G U V (X^M)) : M ≤ a+b+c := by
  obtain ⟨f,g,u,v,nf,ng,nu,nv,x,y,w⟩ := lift
  have h := hidden f g u v (x 0 0) (y 0 0) (w 0 0)
  have gv : Near N (g*v) (G*V) := by
    rw [near_iff,red_mul,red_mul,(near_iff _ _).mp ng,(near_iff _ _).mp nv]
  have neg : X^N ∣ -(g*v) 0 0 - X^c := by
    have sub := gv 0 0
    rw [z,sub_neg_eq_add] at sub
    simpa only [neg_add_rev,sub_eq_add_neg,add_comm] using dvd_neg.mpr sub
  obtain ⟨P,p,e⟩ := leading ha (show X^N ∣ f 0 0 - X^a by rw [←f0];exact nf _ _)
  obtain ⟨Q,q,d⟩ := leading hb (show X^N ∣ u 1 0 - X^b by rw [←u1];exact nu _ _)
  obtain ⟨R,r,t⟩ := leading hc neg
  apply (SmithJet.sharp (n:=M) (a:=a+b+c) (u:=P*Q*R) (by simp [p,q,r])).mp
  have eq : (X:k⟦X⟧)^(a+b+c) * (P*Q*R) = -(f 0 0 * u 1 0 * (g*v) 0 0) := by
    rw [←mul_neg,t,e,d,pow_add,pow_add];ring
  rw [eq]
  exact dvd_neg.mpr h
end
end Selected
