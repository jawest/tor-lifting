import DRMinor
import DRBase
namespace SmithJet
open Finset Matrix PowerSeries
noncomputable section
variable {k : Type} [Field k] {N m n r p : ℕ} {a : ℕ → ℕ}

def Near (N : ℕ) (a : ℕ → ℕ) (M : Matrix (Fin m) (Fin n) k⟦X⟧) : Prop :=
  ∀ i j, X^N ∣ M i j - smith m n X a i j

def Lifts (k : Type) [Field k] (N m n r : ℕ) (a : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ M : Matrix (Fin m) (Fin n) k⟦X⟧, Near N a M ∧
  ∀ (I : Fin (r+1) → Fin m) (J : Fin (r+1) → Fin n),
    Function.Injective I → Function.Injective J → X^p ∣ (M.submatrix I J).det

def Arc (k : Type) [Field k] (N m n r : ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ M : Matrix (Fin m) (Fin n) k⟦X⟧, Near N a M ∧
  ∀ (I : Fin (r+1) → Fin m) (J : Fin (r+1) → Fin n),
    Function.Injective I → Function.Injective J → (M.submatrix I J).det=0

theorem Arc.finite (h : Arc k N m n r a) (p : ℕ) : Lifts k N m n r a p := by
  obtain ⟨M,h,d⟩ := h
  exact ⟨M,h,fun I J i j => by rw [d I J i j]; exact dvd_zero _⟩

theorem first_minor (hm : r<m) (hn : r<n) (h : Valid N r a) (e : a r<N)
    {M : Matrix (Fin m) (Fin n) k⟦X⟧} (near : Near N a M) :
    X^p ∣ (M.submatrix (start hm) (start hn)).det ↔ p≤pref a (r+1) := by
  choose w hw using near
  let C : Matrix (Fin (r+1)) (Fin (r+1)) k⟦X⟧ :=
    Matrix.of fun i j => (if i=j then 1 else 0) + X^(N-a j.val)*w (start hm i) (start hn j)
  have red : (constantCoeff k).mapMatrix C=1 := by
    ext i j
    have lt := (h.asc (Nat.le_of_lt_succ j.isLt)).trans_lt e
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
    rw [mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le (h.cap _)]
    split <;> simp
  rw [eq,det_mul_row (fun j => X^(a j.val)) C,prod_pow_eq_pow_sum,start_sum,sharp u]

theorem can (k : Type) [Field k] (m n : ℕ) (h : Valid N r a) (ar : a r=N) :
    Arc k N m n r a := by
  let D : Matrix (Fin m) (Fin n) k⟦X⟧ :=
    Matrix.of fun i j => if j.val<r then smith m n X a i j else 0
  refine ⟨D,?_,?_⟩
  · intro i j
    by_cases h0 : j.val<r
    · simp [D,h0]
    have eq : a j.val=N := le_antisymm (h.cap _) (ar ▸ h.asc (le_of_not_gt h0))
    simp only [D,of_apply,h0,if_false,smith,eq]
    split <;> simp
  intro I J _ hj
  obtain ⟨j,hj⟩ : ∃ j, ¬ (J j).val<r := by
    by_contra! hs
    have sub : univ.image (fun i => (J i).val) ⊆ range r := by
      intro l hl
      obtain ⟨i,_,rfl⟩ := mem_image.mp hl
      exact mem_range.mpr (hs i)
    have c := card_le_card sub
    rw [(indices (a:=a) J hj).1,card_range] at c
    omega
  apply det_eq_zero_of_column_eq_zero j
  intro i
  simp [D,hj]

theorem finite_test (k : Type) [Field k] (hm : r<m) (hn : r<n) (h : Valid N r a) (p : ℕ) :
    Lifts k N m n r a p ↔ len N r a r=content N r a ∨ p≤bound N r a := by
  rw [h.detect,h.recover]
  constructor
  · rintro ⟨M,u,d⟩
    by_cases e : a r=N
    · exact Or.inl e
    exact Or.inr ((first_minor hm hn h (lt_of_le_of_ne (h.cap _) e) u).mp
      (d _ _ (start_inj hm) (start_inj hn)))
  rintro (h0 | h0)
  · exact (can k m n h h0).finite p
  refine ⟨smith m n X a,fun i j => by simp,?_⟩
  exact fun I J _ hj => dvd_trans (pow_dvd_pow _ h0) (minordiv h.asc I J hj)

theorem arc_test (k : Type) [Field k] (hm : r<m) (hn : r<n) (h : Valid N r a) :
    Arc k N m n r a ↔ len N r a r=content N r a := by
  constructor
  · intro v
    exact ((finite_test k hm hn h _).mp (v.finite (bound N r a+1))).resolve_right (by omega)
  exact fun e => can k m n h (h.detect.mp e)
end
end SmithJet
