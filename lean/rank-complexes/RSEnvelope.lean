import RSExtreme
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace RankSeq
noncomputable section
variable {k : Type} [Field k] {v r : ℕ → ℕ} {N M : ℕ} {A : Maps v k}

def Enabled (v r : ℕ → ℕ) (i : ℕ) := 0 < v i ∧ 0 < v (i+1) ∧ 0 < r i

theorem disabled (i : ℕ) (off : ¬ Enabled v r i)
    {D : Mat (v i) (v (i+1)) k⟦X⟧} (h : Minors 0 (r i+1) D) : D = 0 := by
  apply Matrix.ext; intro j l
  have zero : r i = 0 := Nat.eq_zero_of_not_pos fun p =>
    off ⟨Nat.zero_lt_of_lt j.isLt,Nat.zero_lt_of_lt l.isLt,p⟩
  rw [zero] at h
  have f : 0 ∣ (D.submatrix (fun _ : Fin 1 => j) (fun _ : Fin 1 => l)).det :=
    h (fun _ => j) (fun _ => l)
  rw [zero_dvd_iff,det_fin_one] at f
  exact f

theorem envelope (high : (∃ i, Enabled v r i ∧ Enabled v r (i+1)) → 2*N-1 ≤ M)
    (enough : ∀ i, Active v r i → (r i+1)*(N-1)<M) :
    Together N r A 0 ↔ Together N r A (X^M) := by
  constructor
  · rintro ⟨D,d,u,h⟩
    exact ⟨D,d,fun i I J => dvd_trans (dvd_zero _) (u i I J),
      fun i j l => dvd_trans (dvd_zero _) (h i j l)⟩
  intro lift
  by_cases active : ∃ i, Enabled v r i ∧ Enabled v r (i+1)
  · exact bound _ _ (high active) (fun i h g => enough i ⟨h,g⟩) lift
  obtain ⟨D,d,u,_⟩ := lift
  have exists_small (i : ℕ) : ∃ C, Near N C (D i) ∧ Minors 0 (r i + 1) C := by
    by_cases h : Active v r i
    · exact large _ (u i) (enough i h)
    exact ⟨D i, (near_iff _ _).mpr rfl, inactive i h D _⟩
  choose C near s using exists_small
  refine ⟨C,fun i => (near_iff _ _).mpr (((near_iff _ _).mp (near i)).trans
    ((near_iff _ _).mp (d i))),s,?_⟩
  intro i j l
  by_cases on : Enabled v r i
  · have off : ¬ Enabled v r (i+1) := fun p => active ⟨i,on,p⟩
    rw [disabled _ off (s _),Matrix.mul_zero]; exact dvd_zero _
  rw [disabled _ on (s _),Matrix.zero_mul]; exact dvd_zero _

def isolated (k : Type) [Field k] (v : ℕ → ℕ) (a t : ℕ) : Maps v k :=
  fun i => (X:k⟦X⟧)^a • Matrix.of (fun j l => if i=t ∧ j.val=l.val then 1 else 0)

theorem extreme (k : Type) [Field k] (a t : ℕ) (act : Active v r t) :
    let D := isolated k v a t
    let M := (r t+1)*a
    Together (a+1) r D (X^M) ∧ ¬ Together (a+1) r D (X^(M+1)) := by
  intro D M
  have away (i : ℕ) (h : i ≠ t) : D i = 0 := by
    apply Matrix.ext;intro j l;simp [D,isolated,h]
  constructor
  · refine ⟨D,fun _ => (near_iff _ _).mpr rfl,?_,?_⟩
    · intro i
      by_cases e : i=t
      · subst i; exact scalar_minors _ a (r t+1)
      rw [away i e]
      intro I J; simp
    · intro i j l
      by_cases e : i=t
      · rw [away (i+1) (by omega),Matrix.mul_zero]; exact dvd_zero _
      rw [away i e,Matrix.zero_mul]; exact dvd_zero _
  rintro ⟨E,n,g,_⟩
  let I := SmithJet.start act.1
  let J := SmithJet.start act.2
  let B : Mat (v t) (v (t+1)) k⟦X⟧ :=
    Matrix.of (fun j l => if t=t ∧ j.val=l.val then 1 else 0)
  have iden : B.submatrix I J = 1 := by
    apply Matrix.ext; intro j l; simp [I,J,B,SmithJet.start,Matrix.one_apply,Fin.val_inj]
  have bad : M+1 ≤ M := (barrier (a:=a) B I J iden (E t) (n t)).mp (g t _ _)
  omega
end
end RankSeq
