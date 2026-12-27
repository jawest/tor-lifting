import MSDepth
open PowerSeries Matrix SmithJet TwoStep
namespace ManyStep
noncomputable section
variable {k : Type} [Field k] {F G : ℕ → Type} [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
variable {N : ℕ} {A : Seq F k⟦X⟧} {B : Seq G k⟦X⟧}
variable {E : Pairs F k⟦X⟧} {W : Pairs G k⟦X⟧}

/-- The difference is one boundary in the full Hom complex. -/
theorem naturality (e : factors N A E) (w : factors N B W)
    (f : ∀ i, Matrix (G i) (F i) (ModT k N))
    (chain : ∀ i, f i * red N (A i) = red N (B i) * f (i+1)) :
    ∃ U : ∀ i, Matrix (G i) (F (i+1)) (ModT k N),
      ∀ i, f i * red N (E i) - red N (W i) * f (i+2) =
        red N (B i) * U (i+1) + U i * red N (A (i+1)) := by
  choose g h using fun i => red_surj (f i)
  have high (i : ℕ) : High N (g i * A i - B i * g (i+1)) := by
    rw [high_iff,red_sub,red_mul,red_mul,h,h,chain,sub_self]
  choose V v using fun i => (factor _).mp (high i)
  refine ⟨fun i => red N (V i),?_⟩
  intro i
  have diff : g i * E i - W i * g (i+2) = B i * V (i+1) + V i * A (i+1) := by
    apply cancel (N:=N)
    rw [smul_sub,← Matrix.mul_smul,← Matrix.smul_mul,← e,← w,smul_add,
        ← Matrix.mul_smul,← Matrix.smul_mul,← v,← v,Matrix.mul_sub,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]; abel
  simpa only [red_sub,red_add,red_mul,h] using congrArg (red N) diff
end
end ManyStep
