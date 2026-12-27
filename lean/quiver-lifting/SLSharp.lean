import SLChart
open PowerSeries Matrix
open scoped Classical
namespace Slope
noncomputable section
variable {k J I : Type} [Field k] {n M : ℕ} {R : J → I → Prop}

structure Missing (R : J → I → Prop) (g f : J) (u v : I) : Prop where
  gu : R g u
  fu : R f u
  fv : R f v
  gv : ¬R g v

def hardA (n : ℕ) (g : J) (v : I) : J ⊕ I → ℕ
  | .inl j => if j=g then 0 else n
  | .inr i => if i=v then 0 else n

def hardB (I k : Type) [Field k] (n : ℕ) (g : J) : J ⊕ I → k⟦X⟧
  | .inl j => if j=g then X^n else 0
  | .inr _ => 0

theorem all_visible (n : ℕ) (g : J) (v : I) (i : J ⊕ I) : hardA n g v i < n+1 := by
  cases i <;> simp only [hardA] <;> split <;> omega

variable {g f : J} {u v : I}

theorem realize_hard (k : Type) [Field k] (h : Missing R g f u v) (pos : 0 < n) :
    Consistent (n+1) (3*n) (graph R) (hardA n g v) (stream (hardB I k n g)) := by
  let b : J ⊕ I → k⟦X⟧ := Sum.elim (fun j => if j=g then X^n else 0)
    (fun i => if i=v then 0 else X^n)
  apply consistency (f:=stream b)
  have zero (d : ℕ) (lt : d<n) : coeff k d (X^n) = 0 := by
    exact X_pow_dvd_iff.mp (dvd_refl ((X:k⟦X⟧)^n)) d lt
  constructor
  · rintro (j|i) d lt
    · rfl
    by_cases e : i=v
    · simp [stream,b,e,hardB]
    simp [hardA,e] at lt
    simp [stream,b,hardB,e,zero d (by omega)]
  rintro (j|i) (s|t) ⟨r,_,_⟩ d lt <;> try exact False.elim r
  change R j t at r
  by_cases jg : j=g
  · subst j
    have ne : t ≠ v := by rintro rfl;exact h.gv r
    simp [stream,b,ne]
  by_cases tv : t=v
  · simp [stream,b,tv,jg]
  simp [hardA,tv,jg] at lt
  simp [stream,b,tv,jg,zero d (by omega)]

/-- On every graph containing these three edges but missing the fourth,
the exact last length 3N-3 is attained in a single chart with all pivots
visible. Extra edges need no zero-arrow padding. -/
theorem sharp (k : Type) [Field k] (h : Missing R g f u v) (pos : 0 < n) (M : ℕ) :
    Joint (n+1) R (rows (hardA n g v) (fun _ => 1) (hardB I k n g))
      (cols (hardA n g v) (fun _ => 1) (hardB I k n g)) (X^M) ↔ M ≤ 3*n := by
  rw [chart _ _ _ (fun _ => isUnit_one),minimax_iff]
  constructor
  · intro z
    have step (j : J) (i : I) (r : R j i) :
        Reach (n+1) (graph R) (hardA n g v) (2*n) (.inl j) (.inr i) :=
      .edge ⟨r,all_visible _ _ _ _,all_visible _ _ _ _⟩
        (by have := all_visible n g v (.inl j);have := all_visible n g v (.inr i);omega)
    have path := ((step _ _ h.gu).trans (step _ _ h.fu).symm).trans (step _ _ h.fv)
    have diff : Conflict (n+1) (hardA n g v) (stream (hardB I k n g)) (.inl g) (.inr v) n := by
      simp [Conflict,hardA,hardB,stream]
    have := z _ _ _ _ path diff
    omega
  intro small i j l d p c
  exact small.trans (realize_hard k h pos i j l d p c)

theorem sharp_uniform (k : Type) [Field k] (h : Missing R g f u v) (pos : 0 < n) (M : ℕ) :
    (∀ (A : J → Row k) (B : I → Col k), Joint (n+1) R A B (X^M) →
      Joint (n+1) R A B 0) ↔ 3*n+1 ≤ M := by
  refine ⟨?_,fun hi => matrix_up _ M (by omega) R⟩
  intro good
  by_contra! low
  have arc := good _ _ ((sharp k h pos M).mpr (by omega))
  have := (sharp k h pos (3*(n+1)-2)).mp ((matrix_horizon _ _ _ _).mp arc)
  omega
end
end Slope
