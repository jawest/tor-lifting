import QJSlope
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N M H : ℕ} (q : Shape V E)
variable {r : E → ℕ} {A : Rep q k}

theorem weaken (h : Together q N r A (X^H)) (le : M ≤ H) : Together q N r A (X^M) := by
  obtain ⟨D,d,g,p⟩ := h
  exact ⟨D,d,fun i I J => (pow_dvd_pow _ le).trans (g i I J),
    fun i j l => (pow_dvd_pow _ le).trans (p i j l)⟩

theorem from_arc (h : Together q N r A 0) : Together q N r A (X^M) := by
  obtain ⟨D,d,g,p⟩ := h
  exact ⟨D,d,fun i I J => dvd_trans (dvd_zero _) (g i I J),
    fun i j l => dvd_trans (dvd_zero _) (p i j l)⟩

theorem uniform [Fintype E] (k : Type) [Field k] (r : E → ℕ) (a M : ℕ) (hm : a+1 ≤ M) :
    (∀ A : Rep q k, Together q (a+1) r A (X^M) → Together q (a+1) r A 0) ↔
    (Live q r → 2*a < M) ∧ (∀ i, Effective q r i → (r i+1)*a < M) := by
  constructor
  · intro h
    constructor
    · intro live
      by_contra! small
      obtain ⟨D,ok,bad⟩ := pair_extreme q k a r live
      exact bad (from_arc q (h D (weaken q ok small)))
    · intro i act
      by_contra! small
      have pos : 0 < r i := by
        by_contra! zero
        rw [show r i=0 by omega] at small
        simp at small
        omega
      obtain ⟨D,ok,bad⟩ := det_extreme q k a r i act pos
      exact bad (from_arc q (h D (weaken q ok small)))
  rintro ⟨p,u⟩ A
  exact (envelope q (N:=a+1) (M:=M) (r:=r) (A:=A)
    (fun h => by specialize p h;omega) (by simpa using u)).mpr
end
end QuiverJet
