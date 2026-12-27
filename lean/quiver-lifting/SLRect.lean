import SLSharp
open PowerSeries
namespace Slope
open scoped Classical
noncomputable section
variable {J I k : Type} [Field k] {N n M h : ℕ} {R : J → I → Prop} {a : J ⊕ I → ℕ}

def Rect (R : J → I → Prop) :=
  ∀ g f u v, R g u → R f u → R f v → R g v

def adj (N : ℕ) (R : J → I → Prop) (a : J ⊕ I → ℕ) (j : J) (i : I) :=
  Active N (graph R) a (.inl j) (.inr i)

theorem rect_adj (rect : Rect R) (N : ℕ) (a : J ⊕ I → ℕ) :
    Rect (adj N R a) :=
  fun g f u v gu fu fv => ⟨rect g f u v gu.1 fu.1 fv.1, gu.2.1, fv.2.2⟩

def near (R : J → I → Prop) : (J ⊕ I) → (J ⊕ I) → Prop
  | .inl j, .inr i => R j i
  | .inr i, .inl j => R j i
  | .inl j, .inl l => j=l ∨ ∃ i, R j i ∧ R l i
  | .inr i, .inr l => i=l ∨ ∃ j, R j i ∧ R j l

theorem same (rect : Rect R) {j : J} {i : I} (e : R j i) :
    near R (.inl j) = near R (.inr i) := by
  funext t
  apply propext
  cases t with
  | inl l =>
    change j=l ∨ (∃ u, R j u ∧ R l u) ↔ R l i
    constructor
    · rintro (rfl|⟨u,a,b⟩)
      · exact e
      exact rect l j u i b a e
    exact fun a => .inr ⟨i,e,a⟩
  | inr l =>
    change R j l ↔ i=l ∨ (∃ f, R f i ∧ R f l)
    constructor
    · exact fun a => .inr ⟨j,e,a⟩
    rintro (rfl|⟨f,b,c⟩)
    · exact e
    exact rect j f i l e b c

theorem short {x y : J ⊕ I} (rect : Rect R) (p : Reach N (graph R) a h x y) :
    near (adj N R a) x y := by
  have eq : near (adj N R a) x = near (adj N R a) y := by
    induction p with
    | refl => rfl
    | @edge i j r _ =>
      cases i <;> cases j <;> try exact False.elim r.1
      exact same (rect_adj rect N a) r
    | symm _ ih => exact ih.symm
    | trans _ _ ih ig => exact ih.trans ig
  rw [eq]
  cases y <;> exact Or.inl rfl

theorem short_cost {x y : J ⊕ I} {d : ℕ} (rect : Rect R) (p : Reach N (graph R) a h x y)
    (ix : d<N-a x) (iy : d<N-a y) : Reach N (graph R) a (2*(N-1)-d) x y := by
  have step {j : J} {i : I} (e : adj N R a j i)
      (lo : d<N-a (.inl j) ∨ d<N-a (.inr i)) :
      Reach N (graph R) a (2*(N-1)-d) (.inl j) (.inr i) := by
    have lt := e.2
    exact .edge e (by omega)
  have ne := short rect p
  rcases x with j|i <;> rcases y with l|v
  · rcases ne with rfl|⟨u,e,f⟩
    · exact .refl _
    exact (step e (.inl ix)).trans (step f (.inl iy)).symm
  · exact step ne (.inl ix)
  · exact (step ne (.inr ix)).symm
  rcases ne with rfl|⟨g,e,f⟩
  · exact .refl _
  exact (step e (.inr ix)).symm.trans (step f (.inr iy))

theorem rect_up (rect : Rect R) (hi : 2*N-1 ≤ M) (A : J → Row k) (B : I → Col k)
    (ok : Joint N R A B (X^M)) : Joint N R A B 0 := by
  obtain ⟨p,pr,_⟩ := cover N (samples A B)
  rw [matrix_rule pr,minimax_iff] at ok
  rw [matrix_horizon,matrix_rule pr,minimax_iff]
  intro i j l d path diff
  have := ok _ _ _ _ (short_cost rect path diff.1 diff.2.1) diff
  have := diff.1
  omega

theorem rect_sharp (k : Type) [Field k] (rect : Rect R) {g : J} {u : I} (e : R g u)
    (n M : ℕ) :
    (∀ (A : J → Row k) (B : I → Col k), Joint (n+1) R A B (X^M) →
      Joint (n+1) R A B 0) ↔ 2*n+1 ≤ M := by
  refine ⟨?_,fun hi => rect_up rect (by omega)⟩
  intro good
  by_contra! low
  let a : J ⊕ I → ℕ := fun _ => n
  let b : J ⊕ I → k⟦X⟧ := Sum.elim (fun _ => 0) (fun _ => 1)
  have ok : Joint (n+1) R (rows a (fun _ => 1) b) (cols a (fun _ => 1) b) (X^M) := by
    rw [chart _ _ _ (fun _ => isUnit_one),minimax_iff]
    apply consistency (f:=stream b)
    refine ⟨fun _ _ _ => rfl,?_⟩
    intro i j _ d lt
    unfold a at lt
    exfalso
    omega
  have far := (matrix_horizon _ _ _ _).mp (good _ _ ok)
  rw [chart _ _ _ (fun _ => isUnit_one),minimax_iff] at far
  have p : Reach (n+1) (graph R) a (2*n) (.inl g) (.inr u) :=
    .edge ⟨e,Nat.lt_succ_self _,Nat.lt_succ_self _⟩ (by unfold a;omega)
  have c : Conflict (n+1) a (stream b) (.inl g) (.inr u) 0 := by
    simp [Conflict,a,b,stream]
  have := far _ _ _ _ p c
  omega
end
end Slope
