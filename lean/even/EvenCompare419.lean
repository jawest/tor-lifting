import EvenSample419

namespace EvenCompare419
open OddCentral419 OddJetOrders419 EvenMiddle419 EvenCut419 EvenCycles419
universe u
variable {k : Type u} [Field k] {N i v : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "S" => PowerSeries k
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N
open EvenOrder419 EvenPrecision419 EvenVisible419 EvenRead419

theorem periods {x y z : J} (l : ℕ) :
    Kills (squareAdj x y (z^i)) (square x y (z^i)) (τ^l) ↔ middle x y z i l := by
  have e : squareAdj x y (z^i)= -square x y (z^i) := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [squareAdj,square]
  rw [middle,e]
  simp only [Kills,Matrix.neg_mulVec,neg_eq_zero]
  constructor
  · intro h v hv
    obtain ⟨w,p⟩ := h v hv
    exact ⟨-w,by rw [Matrix.mulVec_neg,neg_neg,p]⟩
  intro h v hv
  obtain ⟨w,p⟩ := h v hv
  exact ⟨-w,by rw [Matrix.mulVec_neg,p]⟩

/-- A termwise alternating isomorphism preserves every lifting answer,
even if the valuations, pivot orientation and units were given separately. -/
theorem same {x y z x' y' z' : J} {a b q a' b' q' : ℕ} (hi : 0 < i)
    (hx : Visible x a) (hy : Visible y b) (hz : Visible z q)
    (bal : a+b=2*i*q) (jet : x*y=z^(2*i))
    (hx' : Visible x' a') (hy' : Visible y' b') (hz' : Visible z' q')
    (bal' : a'+b'=2*i*q') (jet' : x'*y'=z'^(2*i))
    (f : AlternatingIso (square x y (z^i)) (squareAdj x y (z^i))
      (square x' y' (z'^i)) (squareAdj x' y' (z'^i))) :
    min a b=min a' b' ∧ (Formal x y z i ↔ Formal x' y' z' i) ∧
    ∀ m, Lifts x y z i m ↔ Lifts x' y' z' i m := by
  obtain ⟨e,d,p⟩ := EvenRead419.read hi hx hy hz bal jet
  obtain ⟨e',d',p'⟩ := EvenRead419.read hi hx' hy' hz' bal' jet'
  obtain ⟨h,j⟩ := read_unique ((data_iso f).mp d) d'
  refine ⟨h,?_,?_⟩
  · rw [p.2.2.1,p'.2.2.1,h,j]
  intro m
  rw [p.2.2.2.1,p'.2.2.2.1,h,j]

#print axioms periods
#print axioms same
end EvenCompare419

