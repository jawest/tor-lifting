import RSEnvelope
import TSControls
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace RankSeq
noncomputable section
variable {v r : ℕ → ℕ} {a t M : ℕ}

def consecutive (k : Type) [Field k] (v : ℕ → ℕ) (a t : ℕ) : Maps v k :=
  fun i => Matrix.of (fun j l => if (i=t ∨ i=t+1) ∧ j.val=0 ∧ l.val=0 then X^a else 0)

theorem pair_extreme (k : Type) [Field k] (a t : ℕ)
    (act : Enabled v r t) (act' : Enabled v r (t+1)) :
    let D := consecutive k v a t
    Together (a+1) r D (X^(2*a)) ∧ ¬ Together (a+1) r D (X^(2*a+1)) := by
  intro D
  have order (i : ℕ) : High a (D i) := by
    intro j l; simp only [D,consecutive,Matrix.of_apply];split <;> simp
  constructor
  · refine ⟨D,fun _ => (near_iff _ _).mpr rfl,?_,?_⟩
    · intro i
      apply from_inj
      intro I J inj _
      by_cases on : i = t ∨ i = t+1
      · have hr : 0 < r i := by
          rcases on with e|e
          · rw [e]; exact act.2.2
          rw [e];exact act'.2.2
        have row : ∃ j, (I j).val ≠ 0 := by
          by_contra! zero
          have eq : (0 : Fin (r i+1)) = ⟨1,by omega⟩ :=
            inj (Fin.ext ((zero _).trans (zero _).symm))
          exact Nat.zero_ne_one (congrArg Fin.val eq)
        obtain ⟨j,e⟩ := row
        rw [det_eq_zero_of_row_eq_zero j (by intro l; simp [D,consecutive,e])]
        exact dvd_zero _
      have z : D i = 0 := by apply Matrix.ext;intro j l;simp [D,consecutive,on]
      simp [z]
    · intro i j l
      rw [two_mul,pow_add,Matrix.mul_apply]
      exact Finset.dvd_sum fun s _ => mul_dvd_mul (order i j s) (order (i+1) s l)
  intro bad
  have h := (finite_test _ _).mp bad
  have big := rigid (order t) (order (t+1)) (by omega) (by omega) (h.1 t)
  let j : Fin (v t) := ⟨0,act.1⟩
  let l : Fin (v (t+2)) := ⟨0,act'.2.1⟩
  let b : Fin (v (t+1)) := ⟨0,act'.1⟩
  have prod : (D t * D (t+1)) j l = X^(2*a) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single b]
    · simp [D,consecutive,j,b,l,two_mul,pow_add]
    · intro i _ hi
      have ne : i.val ≠ 0 := fun hh => hi (Fin.ext hh)
      simp [D,consecutive,ne]
    · simp
  have m := big j l
  rw [prod] at m
  have impossible := (SmithJet.sharp (k:=k) (n:=2*a+1) (a:=2*a) (u:=1) (by simp)).mp
    (by simpa using m)
  omega

theorem weaken {k : Type} [Field k] {N H : ℕ} {A : Maps v k}
    (h : Together N r A (X^H)) (le : M ≤ H) : Together N r A (X^M) := by
  obtain ⟨D,d,g,p⟩ := h
  exact ⟨D,d,fun i I J => (pow_dvd_pow _ le).trans (g i I J),
    fun i j l => (pow_dvd_pow _ le).trans (p i j l)⟩

theorem uniform (k : Type) [Field k] (v r : ℕ → ℕ) (a M : ℕ) :
    (∀ A : Maps v k, Together (a+1) r A (X^M) → Together (a+1) r A 0) ↔
    ((∃ i, Enabled v r i ∧ Enabled v r (i+1)) → 2*a < M) ∧
    (∀ i, Active v r i → (r i+1)*a < M) := by
  constructor
  · intro h
    constructor
    · rintro ⟨i,p,q⟩
      by_contra! small
      have ⟨ok,bad⟩ := pair_extreme k a i p q
      obtain ⟨D,d,g,u⟩ := h _ (weaken ok small)
      exact bad ⟨D,d,fun i I J => dvd_trans (dvd_zero _) (g i I J),
        fun i j l => dvd_trans (dvd_zero _) (u i j l)⟩
    · intro i act
      by_contra! small
      have ⟨ok,bad⟩ := extreme k a i act
      obtain ⟨D,d,g,u⟩ := h _ (weaken ok small)
      exact bad ⟨D,d,fun i I J => dvd_trans (dvd_zero _) (g i I J),
        fun i j l => dvd_trans (dvd_zero _) (u i j l)⟩
  rintro ⟨p,q⟩ A
  exact (envelope (N:=a+1) (M:=M) (r:=r) (A:=A)
    (fun h => by specialize p h;omega) (by simpa using q)).mpr
end
end RankSeq
