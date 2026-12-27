import AsymProfile419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

theorem normXY {q b₁ b₂ a b u w : ℕ} (i j g : ℕ) (U V : J) (W : Jˣ)
    (ai : a=q*i) (bj : b=q*j) (total : b₁+b₂=q*(i+g+j))
    (u₁ : u ≤ b₁) (u₂ : u ≤ b₂) (au : a≤u) (bu : b≤u)
    (dw : ordEq ((W:J)^(i+g+j)-U*V) (τ^w)) :
    ∃ X Y : J, τ^b₁*U=(τ^q*(W:J))^j*X ∧ τ^b₂*V=(τ^q*(W:J))^i*Y ∧
      ordEq ((τ^q*(W:J))^i) (τ^a) ∧ ordEq ((τ^q*(W:J))^j) (τ^b) ∧
      ordEq ((τ^q*(W:J))^g-X*Y) (τ^(q*g+w)) ∧
      τ^(u-b) ∣ X ∧ τ^(u-a) ∣ Y := by
  have up (n : ℕ) : (↑(W^n) : J)=(W:J)^n := rfl
  let X := τ^(b₁-b)*(U*↑((W^j)⁻¹))
  let Y := τ^(b₂-a)*(V*↑((W^i)⁻¹))
  have ex : X*(W:J)^j=τ^(b₁-b)*U := by
    unfold X
    rw [mul_assoc,mul_assoc,←up,Units.inv_mul,mul_one]
  have ey : Y*(W:J)^i=τ^(b₂-a)*V := by
    unfold Y
    rw [mul_assoc,mul_assoc,←up,Units.inv_mul,mul_one]
  refine ⟨X,Y,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_pow,←pow_mul,←bj,mul_assoc,mul_comm _ X,ex,←mul_assoc,←pow_add,
      Nat.add_sub_of_le (bu.trans u₁)]
  · rw [mul_pow,←pow_mul,←ai,mul_assoc,mul_comm _ Y,ey,←mul_assoc,←pow_add,
      Nat.add_sub_of_le (au.trans u₂)]
  · rw [mul_pow,←pow_mul,ai]
    exact unit_ord _ (W^i)
  · rw [mul_pow,←pow_mul,bj]
    exact unit_ord _ (W^j)
  · have e : ((τ^q*(W:J))^g-X*Y)*↑(W^(i+j))=τ^(q*g)*((W:J)^(i+g+j)-U*V) := by
      have add : b₁-b+(b₂-a)=q*g := by
        rw [Nat.mul_add,Nat.mul_add] at total
        omega
      have ep : X*Y*((W:J)^i*(W:J)^j)=τ^(q*g)*(U*V) := by
        calc
          _ = (X*(W:J)^j)*(Y*(W:J)^i) := by ring
          _ = _ := by rw [ex,ey,←add,pow_add];ring
      rw [sub_mul,up,pow_add,ep,mul_pow,←pow_mul,pow_add,pow_add]
      ring
    intro v
    rw [← unit_ord _ (W^(i+j)) v,e]
    exact mult_ord k N (show ordEq (τ^(q*g)) (τ^(q*g)) from fun _ => Iff.rfl) dw v
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : u-b≤b₁-b)) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : u-a≤b₂-a)) _
end Asym419
