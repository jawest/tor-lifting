import EvenVisible419

namespace EvenRead419
open OddCentral419 OddJetOrders419 EvenMiddle419 EvenCut419 EvenCycles419
universe u
variable {k : Type u} [Field k] {N i v : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "S" => PowerSeries k
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N
open EvenOrder419 EvenPrecision419 EvenVisible419

section Matrices
variable {R : Type u} [CommRing R] {A C D E : M R}

def Content (A : M R) (s : R) : Prop := ∀ i j, s ∣ A i j

theorem through (L R' : M R) {s : R} (h : Content A s) : Content (L*A*R') s := by
  intro i j
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro b _
  apply dvd_mul_of_dvd_left
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro a _
  exact dvd_mul_of_dvd_right (h a b) _

theorem content_iso (f : AlternatingIso A C D E) (s : R) :
    Content A s ↔ Content D s := by
  constructor
  · intro h;exact f.comp1 ▸ through f.even f.oddInv h
  intro h;exact (OddDiagram419.symm f).comp1 ▸ through f.evenInv f.odd h

theorem content_iff (x y w s : R) :
    Content (square x y w) s ↔ s ∣ x ∧ s ∣ y ∧ s ∣ w := by
  constructor
  · intro h
    exact ⟨h 1 0,dvd_neg.mp (h 0 1),h 1 1⟩
  rintro ⟨hx,hy,hw⟩ i j
  fin_cases i <;> fin_cases j <;> simp [square,hx,hy,hw]

theorem periodic {x y z : R} (jet : x*y=z^(2*i)) :
    square x y (z^i)*squareAdj x y (z^i)=0 ∧
    squareAdj x y (z^i)*square x y (z^i)=0 := by
  rw [mul_comm 2 i,pow_mul] at jet
  constructor <;> apply Matrix.ext <;> intro a b <;> fin_cases a <;> fin_cases b <;>
    simp [square,squareAdj,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination jet
end Matrices

def Data (A C : M J) (v e : ℕ) :=
  (∀ n, Content A (τ^n) ↔ n≤v) ∧ (∀ n, Kills A C (τ^n) ↔ e≤n)

theorem read_unique {A C : M J} {v' e e' : ℕ} (h : Data A C v e)
    (g : Data A C v' e') : v=v' ∧ e=e' := by
  exact ⟨le_antisymm ((g.1 _).mp ((h.1 _).mpr le_rfl)) ((h.1 _).mp ((g.1 _).mpr le_rfl)),
    le_antisymm ((h.2 _).mp ((g.2 _).mpr le_rfl)) ((g.2 _).mp ((h.2 _).mpr le_rfl))⟩

theorem data_iso {A C D E : M J} {e : ℕ} (f : AlternatingIso A C D E) :
    Data A C v e ↔ Data D E v e := by
  simp only [Data,content_iso f,transfer f]

theorem read {x y z : J} {a b q : ℕ} (hi : 0 < i)
    (hx : Visible x a) (hy : Visible y b) (hz : Visible z q)
    (bal : a+b=2*i*q) (jet : x*y=z^(2*i)) :
    ∃ e, Data (square x y (z^i)) (squareAdj x y (z^i)) (min a b) e ∧
      Profile x y z i (min a b) e := by
  obtain ⟨e,p,_⟩ := balanced hi hx hy hz bal jet
  refine ⟨e,⟨?_,p.2.1⟩,p⟩
  intro n
  rw [content_iff]
  constructor
  · rintro ⟨f,g,_⟩
    apply le_min
    · by_contra! h;exact hx.2 ((pow_dvd_pow τ h).trans f)
    by_contra! h;exact hy.2 ((pow_dvd_pow τ h).trans g)
  intro h
  have hm : n≤q*i := by rw [mul_assoc,mul_comm i q] at bal;omega
  refine ⟨(pow_dvd_pow τ (le_trans h (min_le_left _ _))).trans hx.1,
    (pow_dvd_pow τ (le_trans h (min_le_right _ _))).trans hy.1,
    (pow_dvd_pow τ hm).trans ?_⟩
  rw [pow_mul];exact pow_dvd_pow_of_dvd hz.1 i

/-- No chosen pivot, diagonal coordinates or lifts occur in the measured data. -/
theorem recover {x y z : J} {a b q e : ℕ} {A C : M J} (hi : 0 < i)
    (hx : Visible x a) (hy : Visible y b) (hz : Visible z q)
    (bal : a+b=2*i*q) (jet : x*y=z^(2*i))
    (f : AlternatingIso (square x y (z^i)) (squareAdj x y (z^i)) A C)
    (m : Data A C v e) : v=min a b ∧ Profile x y z i v e := by
  obtain ⟨d,h,p⟩ := read hi hx hy hz bal jet
  obtain ⟨rfl,rfl⟩ := read_unique ((data_iso f).mpr m) h
  exact ⟨rfl,p⟩

#print axioms periodic
#print axioms data_iso
#print axioms read
#print axioms recover
end EvenRead419

