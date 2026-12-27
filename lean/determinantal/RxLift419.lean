import RxGeo419
import RxDiag419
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

def two (x y : R) : Mat R := fun i j => if i=0 ∧ j=0 then x else if i=1 ∧ j=1 then y else 0

theorem two_small {x y : R} (h : x*y=0) : Small (two x y) := by
  intro i s j l
  by_cases w : i=s
  · subst s;exact mul_comm _ _
  have r (p q : J) : two x y i p * two x y s q = 0 := by
    rcases (by decide : ∀p:I,p=0 ∨ p=1) i with rfl|rfl <;>
      rcases (by decide : ∀p:I,p=0 ∨ p=1) s with rfl|rfl <;>
      simp_all [two,ite_mul,mul_ite,mul_comm y x]
  rw [r,r]

theorem two_map (f : R →+* B) (x y : R) : (two x y).map f = two (f x) (f y) := by
  apply Matrix.ext;intro i j;simp [two,apply_ite f]

theorem square_diag :
    square Δ=Det419.diagJet k N ![a,b] := by
  apply Matrix.ext;intro i j
  rcases (by decide : ∀p:I,p=0 ∨ p=1) i with rfl|rfl <;>
    rcases (by decide : ∀p:I,p=0 ∨ p=1) j with rfl|rfl <;> rfl

theorem lower (M : ℕ) (h : M≤a+b) : reaches k N Δ M := by
  refine ⟨two (Polynomial.X^a) (Polynomial.X^b),?_,?_⟩
  · rw [two_map,map_pow,map_pow];rfl
  · rw [two_map,map_pow,map_pow]
    exact two_small (by rw [←pow_add];exact t_power_zero k h)

theorem upper (ab : a≤b) (bn : b<N) (M : ℕ) (h : reaches k N Δ M) : M≤a+b := by
  obtain ⟨Z,e,d⟩ := h
  have w : (jetMk k N).mapMatrix (square Z)=Det419.diagJet k N ![a,b] :=
    (congrArg square e).trans (square_diag k N a b)
  have g : Det419.reaches k N (Det419.diagJet k N ![a,b]) M := by
    refine ⟨square Z,w,?_⟩
    rw [←Det419.jetker,RingHom.map_det]
    exact square_zero _ d
  have ap : ∀ i : I, ![a,b] i<N := by
    intro i;rcases (by decide : ∀p:I,p=0 ∨ p=1) i with rfl|rfl
    · exact lt_of_le_of_lt ab bn
    · exact bn
  have t := (Det419.visible k N ![a,b] _ 1 1 (by simp) ap M).mp g
  simpa [Fin.sum_univ_two] using t

theorem of_polynomial (Y : Mat D₀) (Z : Mat (Polynomial k)) (e : Z.map (jetMk k N)=Y)
    (h : Small Z) : arc k N Y := by
  let f : Polynomial k →+* PowerSeries k := Polynomial.coeToPowerSeries.ringHom
  refine ⟨Z.map f,?_,?_⟩
  · intro i j
    change (PowerSeries.X : PowerSeries k)^N ∣ (Z i j : PowerSeries k) - (rep k N (Y i j) : PowerSeries k)
    rw [←Polynomial.coe_sub,Det419.dvd_series,←Det419.jetker,map_sub,rep_spec,sub_eq_zero]
    exact congrFun (congrFun e i) j
  · intro i s j l;exact (map_mul f _ _).symm.trans ((congrArg f (h i s j l)).trans (map_mul f _ _))
end Rect419
