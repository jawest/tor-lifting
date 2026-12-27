import SeriesVal419
import SeriesDiff419

noncomputable section
namespace OddSeries419
open CategoryTheory CategoryTheory.Limits
open AToricScalar419 OddCentral419 OddThreshold419
open OddBridge419 (mat basis parity basis_eq inc_eq identify source_test arrow_test)
open AToricAdjacentTor419 AToricFixed419 AToricAdjacentChain419 AToricHomologyTest419
set_option maxHeartbeats 950000
variable {k : Type} [Field k] {N i : ℕ}
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N
local notation "x₀" => AToricPeriodicExact419.Xc k
local notation "y₀" => AToricPeriodicExact419.Yc k
local notation "z₀" => AToricPeriodicExact419.Zc k
local notation "a₀" => z₀^i
local notation "g₀" => AToricPeriodicExact419.rel x₀ y₀ a₀ (z₀*a₀)
local notation "π₀" => fixedMk g₀

variable {s c u b d : ℕ} (q : Bounds i s c u b d N)
local notation "g" => goodPlateau k q
local notation "w" => badPlateau k q

theorem actual_parameters :
    jet g (π₀ x₀)=τ^u ∧ jet w (π₀ x₀)=τ^u ∧
    jet g (π₀ y₀)=τ^b ∧ jet w (π₀ y₀)=τ^b+τ^d ∧
    jet g (π₀ z₀)=τ^c ∧ jet w (π₀ z₀)=τ^c := by
  have := q.lo
  have := q.ord
  have := q.hi
  rw [jetX,jetX,jetY,jetY,jetZ,jetZ,←pow_mul,mul_comm c i,←q.center,
    mul_add,←pow_add,←pow_add,←pow_add,show s+(u-s)=u by omega,
    show s+(b-s)=b by omega,show s+(d-s)=d by omega]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual (n : ℕ) :
    (kills (τ^n) (𝟙 (torSource g)) ↔ s ≤ n) ∧
    (kills (τ^n) (𝟙 (torSource w)) ↔ s ≤ n) ∧
    (kills (τ^n) (torArrow g) ↔ 2*s-u ≤ n) ∧
    (kills (τ^n) (torArrow w) ↔ 2*s-u+(N-d) ≤ n) := by
  have := q.lo
  have := q.ord
  have := q.hi
  have := q.vis
  rw [source_formula,source_formula,←pow_mul,mul_comm c i,←q.center,
    AToricPlateauRing419.dvd_pow_iff k N s n (by omega),arrow_formula,arrow_formula]
  exact ⟨Iff.rfl,Iff.rfl,thresholds k q n⟩

def sources : src g ≅ src w := sameSource g w
def targets : tgt g ≅ tgt w := sameTarget g w

abbrev torTarget {Z X Y : J} (h : Z^i*(Z-X*Y)=0) :=
  ((scalar h).leftDerived 1).obj (ModuleCat.of (AToricPeriodicExact419.Q g₀) (FI g₀ x₀ a₀))

theorem no_square (a : torSource g ≅ torSource w) (b' : torTarget g ≅ torTarget w) :
    torArrow g ≫ b'.hom ≠ a.hom ≫ torArrow w := by
  intro h
  have ha := kills_congr a b' (τ^(2*s-u)) (torArrow g) (torArrow w) h
  obtain ⟨hg,hw⟩ := (actual (k:=k) q (2*s-u)).2.2
  have hx := hw.mp (ha.mp (hg.mpr le_rfl))
  have := q.vis
  omega

theorem strict_family (r : ℕ) :
    Bounds (r+1) (3*r+3) 3 (3*r+4) (3*r+5) (3*r+6) (3*r+7) := by
  constructor <;> omega

end OddSeries419
