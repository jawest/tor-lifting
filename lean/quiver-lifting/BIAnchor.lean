import TSLift
open PowerSeries Matrix TwoStep
namespace Selected
noncomputable section
variable {k : Type} [Field k] {m n l t : Type} [Fintype n] {N H : ℕ}

/- Asymmetric extension of TwoStep.repairAux. The corrected left map
kills any given right kernel family Z, not just its zero columns. -/
set_option maxHeartbeats 1000000 in
theorem anchored (Z : Matrix n t k⟦X⟧) (s : Finset m) (A : Matrix m n k⟦X⟧) (B : Matrix n l k⟦X⟧)
    (az : A * Z = 0) (support : ∀ i ∉ s, ∀ j, A i j = 0) (high : High (N+H-1) (A*B)) :
    ∃ A' B', Near N A' A ∧ Near H B' B ∧ A'*B' = 0 ∧
      (∀ j, (∀ i, A i j = 0) → ∀ i, A' i j = 0) ∧ A' * Z = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases stop : High N A
    · exact ⟨0,B,fun i j => by simpa using stop i j, fun i j => by simp,
        Matrix.zero_mul _,(fun j _ i => rfl), Matrix.zero_mul _⟩
    obtain ⟨i,j,d,v,lt,lower,small,hv,one⟩ := pivot A stop
    have nz : A i j ≠ 0 := by
      intro h
      rw [h,zero_dvd_iff] at small
      exact (pow_ne_zero d X_ne_zero) small
    have mem : i ∈ s := Classical.byContradiction fun h => nz (support i h j)
    have eqn (t : l) : A i j * dot v B t = (A*B) i t := by
      simp only [dot, Finset.mul_sum,← mul_assoc,← hv,Matrix.mul_apply]
    have row (t : l) : X^H ∣ dot v B t := by
      apply (mul_dvd_mul_iff_left nz).mp
      rw [eqn]
      have tmp : A i j * X^H ∣ (X : k⟦X⟧)^(d+H) := by
        rw [pow_add]; exact mul_dvd_mul small (dvd_refl _)
      exact tmp.trans ((pow_dvd_pow (X:k⟦X⟧) (show d+H ≤ N+H-1 by omega)).trans (high i t))
    let C : Matrix m n k⟦X⟧ := Matrix.of (fun k t => A k t - A k j * v t)
    have rest : ∀ k ∉ s.erase i, ∀ t, C k t = 0 := by
      intro k hk t
      by_cases e : k = i
      · subst k; exact sub_eq_zero.mpr (hv t)
      have h : k ∉ s := fun hh => hk (Finset.mem_erase.mpr ⟨e,hh⟩)
      simp [C,support k h]
    have hc : High (N+H-1) (C*B) := by
      intro k t
      have ec : (C*B) k t = (A*B) k t - A k j * dot v B t := by
        simp only [C,Matrix.mul_apply,Matrix.of_apply,sub_mul,Finset.sum_sub_distrib,
          dot,Finset.mul_sum,mul_assoc]
      rw [ec]
      obtain ⟨w,hw⟩ := dvd_trans small (lower k j)
      refine dvd_sub (high k t) ?_
      rw [hw,mul_comm (A i j),mul_assoc,eqn]
      exact dvd_mul_of_dvd_right (high i t) _
    have vz (u : t) : dot v Z u = 0 := by
      apply mul_left_cancel₀ nz
      rw [mul_zero]
      simpa only [dot,Finset.mul_sum,←mul_assoc,←hv,Matrix.mul_apply,Matrix.zero_apply]
        using congrArg (fun M => M i u) az
    have cz : C * Z = 0 := by
      apply Matrix.ext
      intro r u
      have eq : (C*Z) r u = (A*Z) r u - A r j * dot v Z u := by
        simp only [C,Matrix.mul_apply,Matrix.of_apply,sub_mul,Finset.sum_sub_distrib,
          dot,Finset.mul_sum,mul_assoc]
      rw [eq,az,vz];simp
    obtain ⟨G,D,ng,nd,zero,col,gz⟩ := ih _ (Finset.erase_ssubset mem) C cz rest hc
    have gj : ∀ k, G k j = 0 := col j (by intro k; simp [C,one])
    let F : Matrix m n k⟦X⟧ := Matrix.of (fun k t => G k t + A k j * v t)
    let Y : Matrix n l k⟦X⟧ := Matrix.of (fun k t => D k t - if k=j then dot v D t else 0)
    refine ⟨F,Y,?_,?_,?_,?_,?_⟩
    · intro k t
      have h : F k t - A k t = G k t - C k t := by
        simp only [F,C,Matrix.of_apply]; abel
      rw [h]; exact ng k t
    · intro k t
      have nearRow : X^H ∣ dot v D t - dot v B t := by
        unfold dot
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun u _ => by
          rw [←mul_sub]; exact dvd_mul_of_dvd_right (nd u t) _
      have rd := dvd_add nearRow (row t)
      rw [sub_add_cancel] at rd
      change _ ∣ D k t - (if k = j then dot v D t else 0) - B k t
      rw [sub_right_comm]
      exact dvd_sub (nd k t) (by split; exact rd; exact dvd_zero _)
    · apply Matrix.ext
      intro k t
      have gh : (G * Y) k t = (G * D) k t - G k j * dot v D t := by
        simp [Y,Matrix.mul_apply,mul_sub,Finset.sum_sub_distrib,mul_ite]
      have vh : dot v Y t = 0 := by
        simp [dot,Y,mul_sub,Finset.sum_sub_distrib,mul_ite,one]
      have fh : (F * Y) k t = (G*Y) k t + A k j * dot v Y t := by
        simp only [F,Matrix.of_apply,Matrix.mul_apply,add_mul,Finset.sum_add_distrib,
          dot,Finset.mul_sum,mul_assoc]
      rw [fh,gh,vh,zero,gj]; simp
    · intro t empty k
      have vt : v t = 0 := (mul_eq_zero.mp ((hv t).symm.trans (empty i))).resolve_left nz
      have gz := col t (by intro a; simp [C,empty,vt])
      simp [F,gz,vt]
    · apply Matrix.ext
      intro r u
      have eq : (F*Z) r u = (G*Z) r u + A r j * dot v Z u := by
        simp only [F,Matrix.mul_apply,Matrix.of_apply,add_mul,Finset.sum_add_distrib,
          dot,Finset.mul_sum,mul_assoc]
      rw [eq,gz,vz];simp
end
end Selected
