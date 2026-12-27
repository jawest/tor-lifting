import BIShape
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym QuiverJet
namespace Selected
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N : ℕ} {q : Shape V E} (w : Pattern q)

theorem test (h : Rect w) (r : E → ℕ) (A : Rep q k) (x : k⟦X⟧) :
    Joint w N r A x ↔ Local (expand w) N A x ∧ Small q N r A x :=
  (joint_iff w h _ _ _).trans (QuiverJet.split (expand w) _ _ _)

variable [Fintype E]
theorem all_depths {r : E → ℕ} {A : Rep q k} {a : E → ℕ → ℕ} (h : Rect w)
    (data : Profile q N r A a)
    (R : ∀ v, Matrix (Out (expand w) v) (Inp (expand w) v) k⟦X⟧)
    (jet : ∀ v, outgoing (expand w) A v * incoming (expand w) A v = (X:k⟦X⟧)^N • R v)
    (d : ℕ) : Joint w N r A (X^(N+d)) ↔
      (∀ v, Depth (SmithJet.cut N X) (red N (outgoing (expand w) A v))
        (red N (incoming (expand w) A v)) (red N (R v)) (min d N)) ∧
      ∀ i, Active q r i → a i (r i) < N → N+d ≤ SmithJet.pref (a i) (r i+1) := by
  rw [joint_iff w h]
  exact read_all (expand w) (A:=A) (r:=r) (a:=a) data R jet d

/-- A positive loop cap can be redundant by dimension only when its
self-product actually belongs to the selected relations. -/
theorem horizon (h : Rect w) (k : Type) [Field k] (r : E → ℕ) (a M : ℕ)
    (le : a+1 ≤ M) :
    (∀ A : Rep q k, Joint w (a+1) r A (X^M) → Joint w (a+1) r A 0) ↔
    ((∃ e f, w.rel e f ∧ Enabled q r e ∧ Enabled q r f) → 2*a < M) ∧
    (∀ i, Active q r i → (0 < r i → w.rel i i → 2*(r i+1) ≤ q.dim (q.src i)) →
       (r i+1)*a < M) := by
  simp only [joint_iff w h]
  refine (uniform (expand w) k r a M le).trans ?_
  simp only [Live,Effective,incidence w h,and_imp]
  rfl
end
end Selected
