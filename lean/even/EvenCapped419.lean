import EvenAllCases419

namespace EvenCapped419
open OddCentral419 OddJetOrders419 EvenMiddle419 EvenCut419 EvenCycles419
open EvenOrder419 EvenPrecision419 EvenSide419 EvenVisible419 EvenRead419
universe u
variable {k : Type u} [Field k] {N i v : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "S" => PowerSeries k
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N

open EvenAllCases419

noncomputable def ord (x : J) := (AToricPlateauVal419.power_normal_form k N x).choose

theorem ord_spec (x : J) :
    ord x≤N ∧ ∃ u : Jˣ, x=τ^(ord x)*↑u :=
  (AToricPlateauVal419.power_normal_form k N x).choose_spec

theorem ord_dvd (x : J) (hv : v≤N) : τ^v ∣ x ↔ v≤ord x := by
  obtain ⟨_,u,h⟩ := ord_spec x
  calc
    τ^v ∣ x ↔ τ^v ∣ τ^(ord x)*↑u := iff_of_eq (congrArg (τ^v ∣ ·) h)
    _ ↔ v≤ord x := by rw [u.isUnit.dvd_mul_right,pow_dvd_iff k N v _ hv]

theorem ord_zero : ord (0:J)=N := by
  apply le_antisymm (ord_spec _).1
  exact (ord_dvd 0 le_rfl).mp (dvd_zero _)

theorem ord_pow (x : J) (hv : v≤N) : τ^v ∣ x^i ↔ v ≤ i * ord x := by
  obtain ⟨_,u,h⟩ := ord_spec x
  have e : x^i = τ^(i * ord x)*(↑u:J)^i := by
    rw [mul_comm i,pow_mul,←mul_pow,←h]
  rw [e,(u.isUnit.pow i).dvd_mul_right,pow_dvd_iff k N v _ hv]

/-- The unique order capped at precision N, including the zero matrix. -/
noncomputable def least (x y z : J) (i : ℕ) := min N (min (ord x) (min (ord y) (i*ord z)))

theorem cap (x y z : J) (i : ℕ) : Cap (square x y (z^i)) (least x y z i) := by
  refine ⟨min_le_left _ _,?_⟩
  intro l hl
  rw [content_iff,ord_dvd x hl,ord_dvd y hl,ord_pow z hl,least]
  simp only [le_min_iff,hl,true_and]

theorem canonical {x y z : J} (jet : x*y=z^(2*i)) :
    ∃! e, Profile x y z i (least x y z i) e :=
  EvenAllCases419.cases (cap x y z i) jet

theorem inner_only {x y z : J} (jet : x*y=z^(2*i))
    (hz : i*ord z=v) (hx : v<ord x) (hy : v<ord y) :
    least x y z i=v ∧ N≤v+v ∧ Profile x y z i v (v+v-N) ∧
      ¬Formal x y z i ∧ ∀ m, Lifts x y z i m ↔ m≤v+v := by
  have hv := lt_of_lt_of_le hx (ord_spec x).1
  have h : Visible (z^i) v := by
    rw [Visible,ord_pow z hv.le,ord_pow z hv];omega
  have l : least x y z i=v := by unfold least;omega
  obtain ⟨j,p⟩ := EvenAllCases419.strict ((ord_dvd _ hv).mpr hx) ((ord_dvd _ hv).mpr hy) h jet
  refine ⟨l,j,p,?_,?_⟩
  · rw [p.2.2.1];omega
  intro m;rw [p.2.2.2.1];omega

#print axioms canonical
#print axioms inner_only
end EvenCapped419
