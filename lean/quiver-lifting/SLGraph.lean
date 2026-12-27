import Mathlib.Data.Nat.Find
namespace Slope
open scoped Classical
noncomputable section
variable {I C : Type} {N M : ℕ} {R : I → I → Prop} {a : I → ℕ} {b : I → ℕ → C}

def Active (N : ℕ) (R : I → I → Prop) (a : I → ℕ) (i j : I) :=
  R i j ∧ a i < N ∧ a j < N

/-- Walks are undirected. The orientation of R is used only to evaluate arrows. -/
inductive Reach (N : ℕ) (R : I → I → Prop) (a : I → ℕ) (h : ℕ) : I → I → Prop
  | refl (i) : Reach N R a h i i
  | edge {i j} : Active N R a i j → a i+a j ≤ h → Reach N R a h i j
  | symm {i j} : Reach N R a h i j → Reach N R a h j i
  | trans {i j k} : Reach N R a h i j → Reach N R a h j k → Reach N R a h i k

theorem Reach.mono {h l : ℕ} {i j : I} (r : Reach N R a h i j) (le : h ≤ l) :
    Reach N R a l i j := by
  induction r with
  | refl i => exact .refl i
  | edge e p => exact .edge e (Nat.le_trans p le)
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

theorem Reach.bound {h : ℕ} {i j : I} (r : Reach N R a h i j) :
    Reach N R a (2*(N-1)) i j := by
  induction r with
  | refl i => exact .refl i
  | edge e p => exact .edge e (by obtain ⟨_,e,f⟩ := e; omega)
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

def Conflict (N : ℕ) (a : I → ℕ) (b : I → ℕ → C) (i j : I) (d : ℕ) :=
  d < N-a i ∧ d < N-a j ∧ b i d ≠ b j d

def Consistent (N M : ℕ) (R : I → I → Prop) (a : I → ℕ) (b : I → ℕ → C) :=
  ∀ i j h d, Reach N R a h i j → Conflict N a b i j d → M ≤ d+h

def Minimax (N M : ℕ) (R : I → I → Prop) (a : I → ℕ) (b : I → ℕ → C) :=
  ∀ i j (path : ∃ h, Reach N R a h i j) (diff : ∃ d, Conflict N a b i j d),
    M ≤ Nat.find diff + Nat.find path

theorem minimax_iff : Minimax N M R a b ↔ Consistent N M R a b := by
  constructor
  · intro z i j h d p f
    have x : ∃ h, Reach N R a h i j := ⟨_,p⟩
    have y : ∃ d, Conflict N a b i j d := ⟨_,f⟩
    exact Nat.le_trans (z i j x y) (Nat.add_le_add (Nat.find_min' y f) (Nat.find_min' x p))
  intro z i j p d
  exact z i j _ _ (Nat.find_spec p) (Nat.find_spec d)

def Assignment (N M : ℕ) (R : I → I → Prop) (a : I → ℕ) (b f : I → ℕ → C) :=
  (∀ i d, d < N-a i → f i d = b i d) ∧
  ∀ i j, Active N R a i j → ∀ d, d+a i+a j < M → f i d = f j d

theorem propagate {f : I → ℕ → C} (ok : Assignment N M R a b f)
    {i j : I} {d h : ℕ} (p : Reach N R a h i j) (lt : d+h < M) :
    f i d = f j d := by
  induction p with
  | refl _ => rfl
  | edge e le => exact ok.2 _ _ e _ (by omega)
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

theorem consistency {f : I → ℕ → C} (ok : Assignment N M R a b f) :
    Consistent N M R a b := by
  rintro i j h d p ⟨x,y,ne⟩
  apply Nat.le_of_not_lt
  intro lt
  exact ne (((ok.1 i d x).symm.trans (propagate ok p lt)).trans (ok.1 j d y))

/-- The value depends on the set of fixed digits only. This avoids
assuming a globally coherent choice of component representatives. -/
def chooseDigit (fallback : C) (S : C → Prop) :=
  if h : ∃ x, S x then Classical.choose h else fallback

theorem assign (ok : Consistent N M R a b) : ∃ f, Assignment N M R a b f := by
  let S (i : I) (d : ℕ) (c : C) :=
    ∃ j, Reach N R a (M-1-d) i j ∧ d < N-a j ∧ b j d = c
  -- Use one common fallback, even for components with no prescribed digit.
  by_cases emp : Nonempty I
  · let root := Classical.choice emp
    let g (i : I) (d : ℕ) := if d < M then chooseDigit (b root d) (S i d) else b i d
    refine ⟨g,?_,?_⟩
    · intro i d x
      by_cases lt : d < M
      · have hx : ∃ c, S i d c := ⟨b i d,i,.refl _,x,rfl⟩
        simp only [g,if_pos lt,chooseDigit,dif_pos hx]
        obtain ⟨j,path,y,val⟩ := Classical.choose_spec hx
        rw [←val]
        by_contra ne
        have := ok _ _ _ _ path ⟨x,y,Ne.symm ne⟩
        omega
      simp [g,lt]
    intro i j e d z
    have p : Reach N R a (M-1-d) i j := .edge e (by omega)
    have eq : S i d = S j d := by
      funext c; apply propext
      constructor
      · rintro ⟨t,w,h⟩; exact ⟨t,p.symm.trans w,h⟩
      rintro ⟨t,w,h⟩; exact ⟨t,p.trans w,h⟩
    simp only [g,if_pos (show d < M by omega),eq]
  exact ⟨b,fun i => (emp ⟨i⟩).elim,fun i => (emp ⟨i⟩).elim⟩
end
end Slope
