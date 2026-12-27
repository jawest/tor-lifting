import AsymFamily419
import AsymCutoff419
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

theorem defect_floor {q b₁ b₂ w : ℕ} (U V : J) (W : Jˣ)
    (hx : x=τ^b₁*U) (hy : y=τ^b₂*V) (hz : z=τ^q*(W:J))
    (total : b₁+b₂=q*(i+g+j))
    (dw : ordEq ((W:J)^(i+g+j)-U*V) (τ^w)) (pp : x*y=z^i*(z^g*z^j)) :
    N≤b₁+b₂+w := by
  have e : τ^(b₁+b₂)*((W:J)^(i+g+j)-U*V)=0 := by
    rw [hx,hy,hz,←pow_add,←pow_add,mul_pow,←pow_mul,
      show q*(i+(g+j))=b₁+b₂ by rw [total,add_assoc],pow_add] at pp
    rw [pow_add,add_assoc i g j]
    linear_combination -pp
  have hd := (mult_ord k N (show ordEq (τ^(b₁+b₂)) (τ^(b₁+b₂)) from fun _ => Iff.rfl)
    dw _).mpr (dvd_refl _)
  rw [e,zero_dvd_iff] at hd
  exact (dvd_pow_iff k N N _ le_rfl).mp (by rw [hd];exact dvd_zero _)

variable [IsDomain R]
theorem repair {q b₁ b₂ a b u r w : ℕ} (U V W s : R) (ρ : R →+* J)
    (hs : ρ s=τ) (ker : ∀ c, ρ c=0 ↔ s^N ∣ c) (ns : s≠0)
    (qm : q≤max b₁ b₂)
    (units : s^(N-max b₁ b₂) ∣ W^(i+g+j)-U*V → IsUnit U ∧ IsUnit V)
    (W' : Jˣ) (hw : ρ W=W'.val)
    (hx : x=τ^b₁*ρ U) (hy : y=τ^b₂*ρ V) (hz : z=τ^q*(W':J))
    (ai : a=q*i) (bj : b=q*j) (total : b₁+b₂=q*(i+g+j))
    (lo : u=min b₁ b₂) (hi : max b₁ b₂<N) (ap : 0<a) (bp : 0<b)
    (au : a≤u) (bu : b≤u) (hr : r+u=a+b)
    (dw : ordEq ((W':J)^(i+g+j)-ρ U*ρ V) (τ^w)) :
    (a<u → (liftable s U V W b₁ b₂ q (i+g+j) N ↔
      (¬kills (τ^(b-1)) (𝟙 S)) ∧ kills (τ^r) F₀)) ∧
    (liftable s U V W b₁ b₂ q (i+g+j) N ↔
      (¬kills (τ^(b-1)) (𝟙 S)) ∧ (¬kills (τ^(a-1)) (𝟙 T)) ∧ kills (τ^r) F₀) ∧
    (∀ M, reaches s U V W b₁ b₂ q (i+g+j) N M ↔
      liftable s U V W b₁ b₂ q (i+g+j) N ∨ M≤b₁+b₂+w) := by
  have ep := exact_precision k N ρ hs ker total hi lo qm ns units (w:=w)
    (by rw [map_sub,map_pow,map_mul,hw];exact dw) rfl
  have h := defect_floor k N i j g (ρ U) (ρ V) W' hx hy hz total dw p
  have pr := family k N i j g p (ρ U) (ρ V) W' hx hy hz ai bj total lo hi au bu hr dw rfl
  have tests := precision k N i j g p ap bp au bu hr h pr
  refine ⟨fun strict => ?_,ep.1.trans tests.2.1.symm,fun M => ?_⟩
  · rw [ep.1,tests.1]
    omega
  · rw [ep.2,ep.1]

end Asym419
