import AsymFinal419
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

theorem finite {q b₁ b₂ a b u r Ls Lt Q : ℕ} (U V W : Polynomial k) (hw : W.coeff 0≠0)
    (hx : x=τ^b₁*jetMk k N U) (hy : y=τ^b₂*jetMk k N V) (hz : z=τ^q*jetMk k N W)
    (ai : a=q*i) (bj : b=q*j) (total : b₁+b₂=q*(i+g+j))
    (lo : u=min b₁ b₂) (hi : max b₁ b₂<N) (ap : 0<a) (bp : 0<b)
    (au : a≤u) (bu : b≤u) (hr : r+u=a+b)
    (hs : ∀ l, kills (τ^l) (𝟙 S) ↔ Ls≤l)
    (ht : ∀ l, kills (τ^l) (𝟙 T) ↔ Lt≤l)
    (hq : ∀ l, kills (τ^l) F₀ ↔ Q≤l)
    (fail : ¬ liftable PowerSeries.X (U : PowerSeries k) V W b₁ b₂ q (i+g+j) N) :
    ∀ M, reaches Polynomial.X U V W b₁ b₂ q (i+g+j) N M ↔
      M ≤ if max Ls Lt<max a b then N+max Ls Lt else N+a+b-Q := by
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
  have short : b₁+b₂+w<N+u := lt_of_not_ge (mt ps.mpr fail)
  have dp : ordEq (jetMk k N (W^(i+g+j)-U*V)) (τ^w) := by
    rw [map_sub,map_pow,map_mul];exact dw
  have never := trunc_test k N (jetMk k N) rfl (jetker k N) Polynomial.X_ne_zero
    dp (N-max b₁ b₂) (by omega)
  have cut := exact_precision k N (jetMk k N) rfl (jetker k N) total hi lo qm
    Polynomial.X_ne_zero (fun dv => False.elim (by have := never.mp dv;omega)) dp rfl
  rw [←e] at hz dw
  have h := defect_floor k N i j g (jetMk k N U) (jetMk k N V) ω hx hy hz total dw p
  have pr := family k N i j g p (jetMk k N U) (jetMk k N V) ω hx hy hz ai bj total lo hi au bu hr dw rfl
  have tests := precision k N i j g p ap bp au bu hr h pr
  obtain ⟨s₁,s₂,early⟩ := tests.2.2.1 Ls Lt hs ht
  intro M
  rw [cut.2]
  split
  · omega
  · have := tests.2.2.2 (by omega) short Q hq
    omega
end Asym419
