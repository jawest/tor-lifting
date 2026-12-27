import QRFrame
import QJRank
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
open scoped Classical
namespace QuiverJet
noncomputable section
variable {k : Type} [Field k] {m n t b a N : ℕ}

theorem vanish_more (D : Mat m n k⟦X⟧) (h : Minors 0 a D) (le : a ≤ b) :
    Minors 0 b D := by
  induction le with
  | refl => exact h
  | step _ ih => exact RankSeq.drop_minor D _ ih

theorem size_witness (D : Mat m n k⟦X⟧) : ∃ a, RankSeq.ExactRank a D := by
  have h : ∃ a, Minors 0 (a+1) D := ⟨n,columns D⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  generalize e : Nat.find h = a
  cases a with
  | zero =>
    intro low
    have := zero_dvd_iff.mp (low Fin.elim0 Fin.elim0)
    simp at this
  | succ a =>
    intro low
    have := Nat.find_min' h low
    omega

def Allowed (N a : ℕ) (A : Mat m n k⟦X⟧) :=
  ∃ D, Near N D A ∧ Minors 0 (a+1) D

theorem bound_witness (N : ℕ) (A : Mat m n k⟦X⟧) :
    ∃ a, Allowed N a A := ⟨n,A,(near_iff _ _).mpr rfl,columns A⟩

/-- Intrinsic visible rank. The capped Smith readout is proved below. -/
def vis (N : ℕ) (A : Mat m n k⟦X⟧) := Nat.find (bound_witness N A)

theorem visible_iff (A : Mat m n k⟦X⟧) : vis N A ≤ a ↔ Allowed N a A := by
  refine ⟨fun h => ?_,Nat.find_min' (bound_witness N A)⟩
  obtain ⟨D,d,u⟩ := Nat.find_spec (bound_witness N A)
  exact ⟨D,d,vanish_more D u (Nat.succ_le_succ h)⟩

section
open SmithJet Finset
theorem visible_minor {r p : ℕ} {a : ℕ → ℕ} (hm : r<m) (hn : r<n) (asc : Monotone a) (cap : ∀ i, a i ≤ N) (e : a r<N)
    {M : Matrix (Fin m) (Fin n) k⟦X⟧} (near : SmithJet.Near N a M) :
    X^p ∣ (M.submatrix (start hm) (start hn)).det ↔ p≤pref a (r+1) := by
  choose w hw using near
  let C : Matrix (Fin (r+1)) (Fin (r+1)) k⟦X⟧ :=
    Matrix.of fun i j => (if i=j then 1 else 0) + X^(N-a j.val)*w (start hm i) (start hn j)
  have red : (constantCoeff k).mapMatrix C=1 := by
    ext i j
    have lt := (asc (Nat.le_of_lt_succ j.isLt)).trans_lt e
    change constantCoeff k ((if i=j then 1 else 0) + X^(N-a j.val)*w _ _) = _
    rw [map_add,map_mul,map_pow,constantCoeff_X,zero_pow (by omega),zero_mul,add_zero,one_apply]
    split <;> simp
  have u : constantCoeff k C.det=1 := by rw [RingHom.map_det,red,det_one]
  have eq : M.submatrix (start hm) (start hn)=Matrix.of (fun i j => X^(a j.val)*C i j) := by
    apply Matrix.ext
    intro i j
    have f := sub_eq_iff_eq_add'.mp (hw (start hm i) (start hn j))
    rw [submatrix_apply,f]
    simp only [smith,of_apply,start,C,Fin.val_inj]
    rw [mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le (cap _)]
    split <;> simp
  rw [eq,det_mul_row (fun j => X^(a j.val)) C,prod_pow_eq_pow_sum,start_sum,sharp u]

end

def Presentation (N : ℕ) (A : Mat m n k⟦X⟧) (s : ℕ → ℕ) :=
  Nonempty (Normal s (red N A)) ∧ Monotone s ∧ ∀ i, s i ≤ N

theorem vis_smith {A : Mat m n k⟦X⟧} {s : ℕ → ℕ} (h : Presentation N A s) (i : ℕ) :
    vis N A ≤ i ↔ m ≤ i ∨ n ≤ i ∨ s i = N := by
  obtain ⟨⟨w⟩,asc,cap⟩ := h
  rw [visible_iff]
  constructor
  · rintro ⟨D,d,u⟩
    by_contra! neg
    obtain ⟨lt,lt',ne⟩ := neg
    have zero := (u.left w.L).right w.R
    have bad := (visible_minor lt lt' asc cap (lt_of_le_of_ne (cap _) ne)
      (w.near ((near_iff _ _).mp d)) (p:=SmithJet.pref s (i+1)+1)).mp
      (dvd_trans (dvd_zero _) (zero _ _))
    omega
  rintro (lt|lt|eq)
  · exact ⟨A,(near_iff _ _).mpr rfl,vanish_more A
      (by simpa using (columns Aᵀ).transpose) (Nat.succ_le_succ lt)⟩
  · exact ⟨A,(near_iff _ _).mpr rfl,vanish_more A (columns A) (Nat.succ_le_succ lt)⟩
  obtain ⟨D,d,u⟩ := w.ordinary (r:=i)
    ⟨asc,cap,by simp [SmithJet.pref,Finset.sum_range_succ,eq]⟩ eq
  exact ⟨D,(near_iff _ _).mpr d,u⟩
end
end QuiverJet
