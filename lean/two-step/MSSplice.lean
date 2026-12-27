import TSLift
open PowerSeries Matrix SmithJet TwoStep
namespace ManyStep
noncomputable section
variable {k : Type} [Field k] {m n : Type} [Fintype m] [Fintype n] {N : ℕ}

/- Match two representatives without changing their common truncation.
The output is a right multiple of X and a left multiple of Y. -/
set_option maxHeartbeats 1000000 in
theorem spliceAux (s : Finset m) (A B : Matrix m n k⟦X⟧)
    (support : ∀ i ∉ s, ∀ j, A i j = 0) (near : red N B = red N A) :
    ∃ (P : Matrix m m k⟦X⟧) (Q : Matrix n n k⟦X⟧),
      P * B = A * Q ∧ red N (P * B) = red N B := by
  classical
  induction s using Finset.strongInductionOn generalizing A B with
  | _ s ih =>
    by_cases stop : High N A
    · exact ⟨0,0,by simp,by rw [near,(high_iff _).mp stop,Matrix.zero_mul]
                            exact (high_iff _).mp (fun i j => dvd_zero _)⟩
    obtain ⟨i,j,d,v,lt,lower,small,hv,_⟩ := pivot A stop
    have nz : A i j ≠ 0 := by
      intro h
      rw [h,zero_dvd_iff] at small
      exact (pow_ne_zero d X_ne_zero) small
    have mem : i ∈ s := Classical.byContradiction fun h => nz (support i h j)
    choose w hw using fun t => small.trans (lower t j)
    have wi : w i = 1 := mul_left_cancel₀ nz (by rw [← hw,mul_one])
    have divB (t : n) : A i j ∣ B i t := by
      have diff := (near_iff _ _).mpr near i t
      have dd := (small.trans (pow_dvd_pow _ lt.le)).trans diff
      exact (dvd_sub_left (small.trans (lower i t))).mp dd
    choose u hu using divB
    let K : Matrix m m k⟦X⟧ := Matrix.of (fun r a => if a = i then w r else 0)
    let J : (n → k⟦X⟧) → Matrix n n k⟦X⟧ :=
      fun q => Matrix.of (fun a t => if a = j then q t else 0)
    have proj (C : Matrix m n k⟦X⟧) (r : m) (t : n) : (K*C) r t = w r * C i t := by
      simp [K,Matrix.mul_apply,ite_mul]
    have exchange (C : Matrix m n k⟦X⟧) (q : n → k⟦X⟧)
        (hq : ∀ t, C i t = A i j * q t) : K*C = A*J q := by
      apply Matrix.ext; intro r t
      rw [proj,hq,←mul_assoc,mul_comm (w r),← hw]
      simp [J,Matrix.mul_apply,mul_ite]
    have rest : ∀ r ∉ s.erase i, ∀ t, (A - K*A) r t = 0 := by
      intro r hr t
      rw [Matrix.sub_apply,proj]
      by_cases e : r = i
      · rw [e,wi,one_mul,sub_self]
      have h : r ∉ s := fun hh => hr (Finset.mem_erase.mpr ⟨e,hh⟩)
      have wr : w r = 0 := (mul_eq_zero.mp ((hw r).symm.trans (support r h j))).resolve_left nz
      rw [wr,zero_mul,support r h,sub_zero]
    have ne : red N (B-K*B) = red N (A-K*A) := by
      rw [red_sub,red_sub,red_mul,red_mul,near]
    obtain ⟨P,Q,hpq,he⟩ := ih _ (Finset.erase_ssubset mem) _ _ rest ne
    refine ⟨P-P*K+K,Q-J v*Q+J u,?_,?_⟩
    · rw [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,← Matrix.mul_sub,hpq,
        Matrix.sub_mul,exchange A v hv,exchange B u hu,Matrix.mul_assoc,
        Matrix.mul_add,Matrix.mul_sub]
    · rw [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,← Matrix.mul_sub,
        red_add,he,red_sub,sub_add_cancel]

theorem splice (A B : Matrix m n k⟦X⟧) (near : red N B = red N A) :
    ∃ (P : Matrix m m k⟦X⟧) (Q : Matrix n n k⟦X⟧),
      P * B = A * Q ∧ red N (P * B) = red N B :=
  spliceAux Finset.univ A B (by simp) near
end
end ManyStep
