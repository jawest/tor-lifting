import AsymResult419
import AsymNorm419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

open AToricHomologyTest419
variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

variable (i j g : ℕ)
variable {x y z : AToricJetSpecialize419.D k N}
  (p : x*y=z^i*(z^g*z^j))
local notation "S" => source k N i j g p
local notation "T" => target k N i j g p
local notation "F₀" => incl k N i j g p

theorem family {q b₁ b₂ a b u r w h : ℕ} (U V : J) (W : Jˣ)
    (hx : x=τ^b₁*U) (hy : y=τ^b₂*V) (hz : z=τ^q*(W:J))
    (ai : a=q*i) (bj : b=q*j) (total : b₁+b₂=q*(i+g+j))
    (lo : u=min b₁ b₂) (hi : max b₁ b₂<N) (au : a≤u) (bu : b≤u) (hr : r+u=a+b)
    (dw : ordEq ((W:J)^(i+g+j)-U*V) (τ^w)) (eh : h=b₁+b₂+w) :
    (∀ l, kills (τ^l) (𝟙 S) ↔ b≤l ∨ h≤N+l) ∧
    (∀ l, kills (τ^l) (𝟙 T) ↔ a≤l ∨ h≤N+l) ∧
    (N+b ≤ h → ∀ n, kills (τ^(r+n)) F₀ ↔ N+u≤h+n ∨ u≤a+n) := by
  obtain ⟨X,Y,x',y',oa,ob,od,dx,dy⟩ := normXY k N i j g U V W ai bj total
    (by omega : u ≤ b₁) (by omega) au bu dw
  subst x y z
  apply actual_profile k N i j g p x' y' oa ob od (by omega : u≤N) au bu hr dx dy h
  rw [Nat.mul_add,Nat.mul_add] at total
  omega

end Asym419
