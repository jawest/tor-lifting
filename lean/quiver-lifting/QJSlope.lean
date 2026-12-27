import QJLimit
import RSExtreme
import TSControls
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N M : ℕ} (q : Shape V E)

def spike [DecidableEq E] (k : Type) [Field k] (a : ℕ) (e f : E) : Rep q k :=
  fun i => Matrix.of (fun j l => if (i=e ∨ i=f) ∧ j.val=0 ∧ l.val=0 then X^a else 0)

theorem pair_extreme (k : Type) [Field k] (a : ℕ) (r : E → ℕ) (h : Live q r) :
    ∃ D : Rep q k, Together q (a+1) r D (X^(2*a)) ∧ ¬ Together q (a+1) r D (X^(2*a+1)) := by
  classical
  obtain ⟨e,f,eq,act,act'⟩ := h
  let D := spike q k a e f
  have order (i : E) : High a (D i) := by
    intro j l; simp only [D,spike,Matrix.of_apply];split <;> simp
  have rowsHigh (v : V) : High a (outgoing q D v) := fun i _ => order i.1.val i.2 _
  have colsHigh (v : V) : High a (incoming q D v) := fun _ j => order j.1.val _ j.2
  refine ⟨D,⟨D,fun _ => (near_iff _ _).mpr rfl,?_,?_⟩,?_⟩
  · intro i
    apply from_inj
    intro I J inj _
    by_cases on : i=e ∨ i=f
    · have hr : 0 < r i := by
        rcases on with t|t
        · rw [t]; exact act.2.2
        rw [t];exact act'.2.2
      have hasrow : ∃ j, (I j).val ≠ 0 := by
        by_contra! zero
        have heq : (0 : Fin (r i+1)) = ⟨1,by omega⟩ :=
          inj (Fin.ext ((zero _).trans (zero _).symm))
        exact Nat.zero_ne_one (congrArg Fin.val heq)
      obtain ⟨j,t⟩ := hasrow
      rw [det_eq_zero_of_row_eq_zero j (by intro l; simp [D,spike,t])]
      exact dvd_zero _
    have z : D i = 0 := by apply Matrix.ext;intro j l;simp [D,spike,on]
    simp [z]
  · intro i j l
    rw [two_mul,pow_add,Matrix.mul_apply]
    exact Finset.dvd_sum fun s _ => mul_dvd_mul (rowsHigh i j s) (colsHigh i s l)
  intro bad
  have atV := (split q _ _ _).mp bad |>.1 (q.src e)
  have big := rigid (rowsHigh (q.src e)) (colsHigh (q.src e))
    (N:=a+1) (M:=2*a+1) (by omega) (by omega) atV
  let j := row q (e:=e) rfl ⟨0,act.1⟩
  let l := col q (f:=f) eq.symm ⟨0,act'.2.1⟩
  let b : AtV q (q.src e) := ⟨0,act.2.1⟩
  have prod : (outgoing q D (q.src e) * incoming q D (q.src e)) j l = X^(2*a) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single b]
    · simp [outgoing,incoming,j,l,row,col,D,spike,b,two_mul,pow_add]
    · intro i _ hi
      have ne : i.val ≠ 0 := fun hh => hi (Fin.ext hh)
      simp [outgoing,D,spike,j,row,ne]
    · simp
  have m := big j l
  rw [prod] at m
  have impossible := (SmithJet.sharp (k:=k) (n:=2*a+1) (a:=2*a) (u:=1) (by simp)).mp
    (by simpa using m)
  omega

def corner [DecidableEq E] (k : Type) [Field k] (t : E) (p : ℕ) : Rep q k :=
  fun i => Matrix.of (fun j l =>
    if i=t ∧ l.val<p ∧ j.val+l.val+1=q.dim (q.dst i) then 1 else 0)

theorem det_extreme (k : Type) [Field k] (a : ℕ) (r : E → ℕ) (t : E)
    (act : Effective q r t) (pos : 0 < r t) :
    ∃ D : Rep q k, Together q (a+1) r D (X^((r t+1)*a)) ∧
      ¬ Together q (a+1) r D (X^((r t+1)*a+1)) := by
  classical
  let B := corner q k t (r t+1)
  let D : Rep q k := fun e => (X:k⟦X⟧)^a • B e
  have away (i : E) (h : i ≠ t) : D i = 0 := by
    apply Matrix.ext;intro j l;simp [D,B,corner,h]
  refine ⟨D,⟨D,fun _ => (near_iff _ _).mpr rfl,?_,?_⟩,?_⟩
  · intro i
    by_cases e : i=t
    · subst i; exact RankSeq.scalar_minors _ a (r t+1)
    rw [away i e]
    intro I J; simp
  · rintro v ⟨⟨e,he⟩,i⟩ ⟨⟨f,hf⟩,j⟩
    rw [Matrix.mul_apply]
    apply Finset.dvd_sum
    intro l _
    by_cases p : e=t
    · subst e
      by_cases g : f=t
      · subst f
        have room := act.2 pos (he.trans hf.symm)
        have room' : 2*(r t+1) ≤ q.dim (q.dst t) := by rwa [hf,←he]
        by_cases low : l.val < r t+1
        · have no : ¬ l.val+j.val+1=q.dim (q.dst t) ∨ ¬ j.val < r t+1 := by omega
          rcases no with no|no <;> simp [incoming,D,B,corner,no]
        simp [outgoing,D,B,corner,low]
      simp [incoming,away f g]
    simp [outgoing,away e p]
  rintro ⟨C,n,g,_⟩
  have le := act.1.1
  let I : Fin (r t+1) → AtV q (q.dst t) := fun j => ⟨q.dim (q.dst t)-1-j.val,by omega⟩
  let J := SmithJet.start act.1.2
  have iden : (B t).submatrix I J = 1 := by
    apply Matrix.ext;intro i j
    simp only [B,corner,submatrix_apply,of_apply,I,J,SmithJet.start,Matrix.one_apply]
    by_cases e : i = j
    · subst i; rw [if_pos (by exact ⟨trivial,j.isLt,by omega⟩),if_pos rfl]
    rw [if_neg (by intro p; exact e (Fin.ext (by omega))),if_neg e]
  have b := (RankSeq.barrier (a:=a) (B t) I J iden (C t) (n t)).mp (g t I J)
  omega
end
end QuiverJet
