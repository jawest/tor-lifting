import RxAnswer419
noncomputable section
namespace Rect419
open CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {R B : Type} [CommRing R] [CommRing B]
open AToricJetSpecialize419 AToricPlateauRing419
variable (k : Type) [Field k] (N a b : ℕ)
local notation "D₀" => D k N
local notation "τ" => t k N
local notation "Δ" => diag k N a b
theorem diag_small (h : N≤a+b) : Small Δ :=
  two_small (by rw [←pow_add];exact t_power_zero k h)

theorem check_diag (ab : a≤b) (bn : b≤N) (h : N≤a+b) :
    let Z := Tor k N Δ (diag_small k N a b h)
    (∀j,(Cyclic k N Z j ↔ a+b-N ≤ j) ∧ (Killed k N Z j ↔ a≤j)) ∧
    (arc k N Δ ↔ b=N) ∧
    (∀M, reaches k N Δ M ↔ b=N ∨ M≤a+b) :=
  (answer k N a b Δ _ 1 1 (by simp) ab bn).2

/-- Same annihilator, different arc and cyclicity. -/
theorem same_max :
    let W := Tor k 2 (diag k 2 1 1) (diag_small k 2 1 1 (by decide))
    let U := Tor k 2 (diag k 2 1 2) (diag_small k 2 1 2 (by decide))
    (∀j, Killed k 2 W j ↔ Killed k 2 U j) ∧
    Cyclic k 2 W 0 ∧ ¬Cyclic k 2 U 0 ∧
    ¬arc k 2 (diag k 2 1 1) ∧ arc k 2 (diag k 2 1 2) ∧
    (∀M,reaches k 2 (diag k 2 1 1) M ↔ M≤2) := by
  obtain ⟨w,h,m⟩ := check_diag k 2 1 1 (by decide) (by decide) (by decide)
  obtain ⟨u,g,_⟩ := check_diag k 2 1 2 (by decide) (by decide) (by decide)
  exact ⟨fun j => (w j).2.trans (u j).2.symm,(w 0).1.mpr (by decide),
    mt (u 0).1.mp (by decide),mt h.mp (by decide),g.mpr rfl,
    fun M => (m M).trans (or_iff_right (by decide))⟩

/-- The former square collision separates by the third column. -/
theorem same_min :
    let W := Tor k 3 (diag k 3 2 2) (diag_small k 3 2 2 (by decide))
    let U := Tor k 3 (diag k 3 1 3) (diag_small k 3 1 3 (by decide))
    (∀j, Cyclic k 3 W j ↔ Cyclic k 3 U j) ∧
    ¬Killed k 3 W 1 ∧ Killed k 3 U 1 ∧
    ¬arc k 3 (diag k 3 2 2) ∧ arc k 3 (diag k 3 1 3) ∧
    (∀M,reaches k 3 (diag k 3 2 2) M ↔ M≤4) := by
  obtain ⟨w,h,m⟩ := check_diag k 3 2 2 (by decide) (by decide) (by decide)
  obtain ⟨u,g,_⟩ := check_diag k 3 1 3 (by decide) (by decide) (by decide)
  exact ⟨fun j => (w j).1.trans (u j).1.symm, mt (w 1).2.mp (by decide),
    (u 1).2.mpr (by decide),mt h.mp (by decide),g.mpr rfl,
    fun M => (m M).trans (or_iff_right (by decide))⟩
end Rect419
