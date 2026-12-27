import SYNormal
import SYRead
namespace SmithJet.Sym
open Matrix PowerSeries
noncomputable section
variable {k : Type} [Field k] {m n N : ℕ} {a : ℕ → ℕ}

/-- The actual map between adjacent coefficient rings. -/
def down (k : Type) [Field k] (N : ℕ) : ModT k N →+* ModT k (N-1) :=
  Ideal.Quotient.lift _ (cut (N-1)) (by
    intro f h
    rw [null_iff]
    exact dvd_trans (pow_dvd_pow _ (Nat.sub_le N 1)) (Ideal.mem_span_singleton.mp h))

theorem down_cut (v : k⟦X⟧) : down k N (cut N v)=cut (N-1) v := rfl

theorem down_matrix (M : Mat m n k⟦X⟧) :
    (M.map (cut N)).map (down k N)=M.map (cut (N-1)) := rfl

theorem down_smith :
    ((smith m n (X:k⟦X⟧) a).map (cut N)).map (down k N)=
      (smith m n X (chop (N-1) a)).map (cut (N-1)) := by
  rw [down_matrix]
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,smith,of_apply,chop]
  split
  · by_cases small : a j.val≤N-1
    · rw [min_eq_right small]
    rw [min_eq_left (le_of_not_ge small),
        (null_iff _).mpr (pow_dvd_pow _ (le_of_not_ge small)),eq_comm,null_iff]
  rfl

def Normal.restrict {A : Mat m n (ModT k N)} (s : Normal a A) :
    Normal (chop (N-1) a) (A.map (down k N)) where
  U := s.U
  L := s.L
  V := s.V
  R := s.R
  ul := s.ul
  vr := s.vr
  rv := s.rv
  eqn := by
    have e := congrArg (fun B : Mat m n (ModT k N) => B.map (down k N)) s.eqn
    dsimp only at e
    rw [Matrix.map_mul,Matrix.map_mul,down_matrix,down_matrix,down_smith] at e
    exact e
end
end SmithJet.Sym
