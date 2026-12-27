import RxChange419
import DetArc419
noncomputable section
namespace Rect419
open CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {R B : Type} [CommRing R] [CommRing B]

theorem small_mul (U : Matrix I I R) (X : Mat R) (V : Matrix J J R)
    (h : Small X) : Small (U*X*V) := by
  intro i s j l
  have z : X *ᵥ (V *ᵥ edge (U*X*V) i j l)=0 :=
    cycles X h (move U X V _ (onEdge _ _ _ _))
  apply sub_eq_zero.mp
  rw [←edge_apply,←mulVec_mulVec,←mulVec_mulVec,z,mulVec_zero];rfl

abbrev square (X : Mat R) : Matrix I I R :=
  X.submatrix id (fun i : Fin 2 => i.castSucc)

theorem square_zero (Y : Mat R) (d : Small Y) : (square Y).det=0 := by
  rw [Matrix.det_fin_two]
  exact sub_eq_zero.mpr (d 0 1 0 1)

open AToricJetSpecialize419 AToricPlateauRing419
variable (k : Type) [Field k] (N : ℕ)
local notation "D₀" => D k N
local notation "ρ" => jetMk k N
local notation "S" => PowerSeries k
local notation "T" => (PowerSeries.X : PowerSeries k)

def reaches (Y : Mat D₀) (M : ℕ) :=
  ∃ Z : Mat (Polynomial k), Z.map ρ=Y ∧ Small (Z.map (jetMk k M))
def arc (Y : Mat D₀) :=
  ∃ Z : Mat S, (∀i j,T^N ∣ Z i j - (rep k N (Y i j) : S)) ∧ Small Z

theorem arc_reach (Y : Mat D₀) (g : arc k N Y) (M : ℕ) : reaches k N Y M := by
  obtain ⟨W,r,d⟩ := g
  choose Z z e using fun i j => Det419.approximates k N (W i j) (r i j) M
  refine ⟨Z,Matrix.ext z,?_⟩
  intro i s j l
  let f := Ideal.Quotient.mk (Ideal.span {T^(N+M)})
  have eq (a b : S) : f a=f b ↔ T^(N+M) ∣ a-b :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have z' (p q) := (eq _ _).mpr (e p q)
  change jetMk k M _*jetMk k M _=jetMk k M _*jetMk k M _
  rw [←map_mul,←map_mul,←sub_eq_zero,←map_sub,Det419.jetker,←Det419.dvd_series]
  apply dvd_trans (pow_dvd_pow _ (Nat.le_add_left M N))
  rw [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_mul,←eq,map_mul,map_mul,
    ←z',←z',←z',←z',←map_mul,←map_mul,d i s j l]

theorem rect_map {α β γ : Type} [Fintype β] (f : R →+* B)
    (C : Matrix α β R) (D : Matrix β γ R) :
    (C*D).map f = C.map f * D.map f := by
  apply Matrix.ext;intro i j;simp [Matrix.mul_apply]

theorem multiply (Y : Mat D₀) (U : Matrix I I D₀) (V : Matrix J J D₀)
    (M : ℕ) (g : reaches k N Y M) : reaches k N (U*Y*V) M := by
  obtain ⟨Z,h,d⟩ := g
  obtain ⟨W,f⟩ := Det419.any_preimage k N U
  obtain ⟨L,l⟩ := Det419.any_preimage k N V
  refine ⟨W*Z*L,?_,?_⟩
  · rw [rect_map,rect_map,h]
    exact congrArg₂ (· * ·) (congrArg (· * Y) f) l
  · rw [rect_map,rect_map];exact small_mul _ _ _ d
end Rect419
