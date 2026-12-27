import AsymTor419
import AsymProfile419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

open AToricHomologyTest419 AToricFixed419 AToricPeriodicExact419

variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

variable (i j g : ℕ)
local notation "x₀" => AToricPeriodicExact419.Xc k
local notation "y₀" => AToricPeriodicExact419.Yc k
local notation "z₀" => AToricPeriodicExact419.Zc k
local notation "a₀" => z₀^i
local notation "b₀" => z₀^j
local notation "c₀" => z₀^g
local notation "r₀" => rel x₀ y₀ a₀ (c₀*b₀)
local notation "π" => fixedMk r₀

theorem geometry :
    r₀ ≠ 0 ∧ Prime x₀ ∧ ¬ x₀ ∣ a₀ ∧ ¬ x₀ ∣ c₀*a₀ := by
  rw [←pow_add,←pow_add]
  exact ⟨(cone_hyp k i (g+j)).1,(cone_hyp k i (g+j)).2.1,
    (cone_hyp k i (g+j)).2.2,(cone_hyp k (g+i) j).2.2⟩

variable {x y z : AToricJetSpecialize419.D k N}
  (p : x*y=z^i*(z^g*z^j))
def jet (p : x*y=z^i*(z^g*z^j)) : AToricPeriodicExact419.Q r₀ →+* J :=
  Ideal.Quotient.lift _ (eval3 k ((jetMk k N).comp Polynomial.C) x y z) (by
    intro a ha
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    simp only [AToricPeriodicExact419.rel,map_sub,map_mul,map_pow]
    have hX : (eval3 k ((jetMk k N).comp Polynomial.C) x y z) x₀ = x := eval3_x k _ _ _ _
    have hY : (eval3 k ((jetMk k N).comp Polynomial.C) x y z) y₀ = y := eval3_y k _ _ _ _
    have hZ : (eval3 k ((jetMk k N).comp Polynomial.C) x y z) z₀ = z := eval3_z k _ _ _ _
    rw [hX,hY,hZ,p,sub_self,zero_mul])
local notation "φ" => jet k N i j g p

theorem jetX : φ (π x₀)=x := eval3_x k _ _ _ _
theorem jetY : φ (π y₀)=y := eval3_y k _ _ _ _
theorem jetZ : φ (π z₀)=z := eval3_z k _ _ _ _

abbrev source := torS x₀ y₀ a₀ b₀ c₀ φ
abbrev target := torT x₀ y₀ a₀ b₀ c₀ φ
abbrev incl := torInc x₀ y₀ a₀ b₀ c₀ φ
local notation "H" => geometry k i j g

theorem source_iff (l : ℕ) :
    kills (τ^l) (𝟙 (source k N i j g p)) ↔ EndKill x y (z^g*z^i) (z^j) (τ^l) := by
  rw [source,actual_S x₀ y₀ a₀ b₀ c₀ φ H.1 H.2.1 H.2.2.2]
  simp only [map_pow,jetX,jetY,jetZ]

theorem target_iff (l : ℕ) :
    kills (τ^l) (𝟙 (target k N i j g p)) ↔ EndKill x y (z^i) (z^g*z^j) (τ^l) := by
  rw [target,actual_T x₀ y₀ a₀ b₀ c₀ φ H.1 H.2.1 H.2.2.1]
  simp only [map_pow,jetX,jetY,jetZ]

theorem image_iff (l : ℕ) :
    kills (τ^l) (incl k N i j g p) ↔ ArrKill x y (z^i) (z^j) (z^g) (τ^l) := by
  rw [incl,actual_image x₀ y₀ a₀ b₀ c₀ φ H.1 H.2.1 H.2.2.1 H.2.2.2]
  simp only [map_pow,jetX,jetY,jetZ]

end Asym419
