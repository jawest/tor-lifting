import AsymSeries419
import AsymBridge419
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

/-- Strict target, larger-pivot and universal two-endpoint tests over k[[t]]. -/
theorem arc {q b₁ b₂ a b u r : ℕ} (U V W : Polynomial k) (hw : W.coeff 0≠0)
    (hx : x=τ^b₁*jetMk k N U) (hy : y=τ^b₂*jetMk k N V) (hz : z=τ^q*jetMk k N W)
    (ai : a=q*i) (bj : b=q*j) (total : b₁+b₂=q*(i+g+j))
    (lo : u=min b₁ b₂) (hi : max b₁ b₂<N) (ap : 0<a) (bp : 0<b)
    (au : a≤u) (bu : b≤u) (hr : r+u=a+b) :
    let arcExists := liftable PowerSeries.X (U : PowerSeries k) V W b₁ b₂ q (i+g+j) N
    let fullS := ¬kills (τ^(b-1)) (𝟙 S)
    let fullT := ¬kills (τ^(a-1)) (𝟙 T)
    let image := kills (τ^r) F₀
    (fullS ∧ image ↔ arcExists ∨ (a=u ∧ fullS)) ∧
    (a<u → (arcExists ↔ fullS ∧ image)) ∧
    (arcExists ↔ fullS ∧ fullT ∧ image) ∧
    (arcExists ↔ (if b<a then fullT else fullS) ∧ image) := by
  have qi : 0 < i := by
    by_contra! hi'
    rw [show i=0 by omega,mul_zero] at ai
    omega
  have qm : q≤max b₁ b₂ := by
    have := Nat.le_mul_of_pos_right q qi
    omega
  obtain ⟨ω, e⟩ := AToricPlateauVal419.jetUnit k N W hw
  obtain ⟨w,_,c,hc⟩ := AToricPlateauVal419.power_normal_form k N
    ((jetMk k N W)^(i+g+j)-jetMk k N U*jetMk k N V)
  have dw : ordEq ((jetMk k N W)^(i+g+j)-jetMk k N U*jetMk k N V) (τ^w) := by
    rw [hc];exact unit_ord _ c
  have ps := ps_test k N U V W total hi lo qm hw dw
  rw [←e] at hz dw
  have h := defect_floor k N i j g (jetMk k N U) (jetMk k N V) ω hx hy hz total dw p
  have pr := family k N i j g p (jetMk k N U) (jetMk k N V) ω hx hy hz ai bj total lo hi au bu hr dw rfl
  have tests := precision k N i j g p ap bp au bu hr h pr
  dsimp only
  refine ⟨?_,?_,ps.trans tests.2.1.symm,?_⟩
  · rw [tests.1,ps,pr.1]
    omega
  · intro strict
    rw [tests.1,ps]
    omega
  · rw [ps,←tests.2.1,pr.1,pr.2.1]
    split <;> constructor <;> intro h'
    · exact ⟨h'.2.1,h'.2.2⟩
    · exact ⟨by omega,h'⟩
    · exact ⟨h'.1,h'.2.2⟩
    · exact ⟨h'.1,by omega,h'.2⟩
end Asym419
