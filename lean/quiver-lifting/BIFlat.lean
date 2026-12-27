import BISharp
import BISelect
open PowerSeries Matrix TwoStep QuiverJet
namespace Selected
noncomputable section
variable {k V E : Type} [Field k] {s t : E → V} {N M : ℕ}

abbrev flat (s t : E → V) : Shape V E := ⟨s,t,fun _ => 2⟩
abbrev Square (k : Type) [Field k] := Matrix (Fin 2) (Fin 2) k⟦X⟧
variable (w : Pattern (flat s t))

theorem flat_rel (D : E → Square k) (x : k⟦X⟧) :
    Relations w D x ↔ ∀ i j, w.rel i j → ∀ a b, x ∣ (D i * D j) a b := by
  constructor
  · intro h i j e a b; exact h i j e a b
  intro h i j e a b; exact h i j e a b

structure Missing (f g u v : E) : Prop where
  fu : w.rel f u
  fv : w.rel f v
  gu : w.rel g u
  gv : ¬ w.rel g v

theorem not_rect : ¬ Rect w ↔ ∃ f g u v, Missing w f g u v := by
  unfold Rect
  push_neg
  constructor
  · rintro ⟨f,v,g,u,a,b,c,d⟩
    exact ⟨f,g,u,v,b,a,c,d⟩
  rintro ⟨f,g,u,v,r⟩
  exact ⟨f,v,g,u,r.fv,r.fu,r.gu,r.gv⟩

def O (u : k⟦X⟧) : Square k := !![u,0;0,0]
def G (u : k⟦X⟧) : Square k := !![1,-u;0,0]
def B (u : k⟦X⟧) : Square k := !![0,u*u;0,u]
def C (k : Type) [Field k] : Square k := !![0,0;0,1]

def exampleAt [DecidableEq E] (f g u v : E) (x : k⟦X⟧) (e : E) : Square k :=
  if e=f then O x else if e=g then G x else if e=u then B x else if e=v then C k else 0

variable {w} {f g u v : E}

theorem disjoint (loopless : ∀ i, s i ≠ t i) (r : Missing w f g u v) :
    f ≠ g ∧ u ≠ v ∧ f ≠ u ∧ f ≠ v ∧ g ≠ u ∧ g ≠ v ∧
    (∀ i j, (i=f ∨ i=g) → (j=f ∨ j=g) → ¬ w.rel i j) ∧
    (∀ i j, (i=u ∨ i=v) → (j=u ∨ j=v) → ¬ w.rel i j) := by
  have o (i : E) (h : i=f ∨ i=g) : s i=t u := by
    rcases h with rfl|rfl
    · exact w.atVertex r.fu
    exact w.atVertex r.gu
  have a (i : E) (h : i=u ∨ i=v) : t i=t u := by
    rcases h with rfl|rfl
    · rfl
    exact (w.atVertex r.fv).symm.trans (w.atVertex r.fu)
  have ne (i j : E) (hi : i=f ∨ i=g) (hj : j=u ∨ j=v) : i ≠ j := by
    rintro rfl
    exact loopless i ((o i hi).trans (a i hj).symm)
  refine ⟨fun e => r.gv (e ▸ r.fv),fun e => r.gv (e ▸ r.gu),
    ne f u (.inl rfl) (.inl rfl),ne f v (.inl rfl) (.inr rfl),
    ne g u (.inr rfl) (.inl rfl),ne g v (.inr rfl) (.inr rfl),?_,?_⟩
  · intro i j hi hj x
    exact loopless j (((o j hj).trans (o i hi).symm).trans (w.atVertex x))
  intro i j hi hj x
  exact loopless i (((w.atVertex x).trans (a j hj)).trans (a i hi).symm)

theorem local_products (a : ℕ) (k : Type) [Field k] :
    let x := (X:k⟦X⟧)^a
    High (3*a) (O x * B x) ∧ O x * C k = 0 ∧ G x * B x = 0 ∧
      B x * O x = 0 ∧ B x * G x = 0 ∧ C k * O x = 0 ∧ C k * G x = 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [O,B,Matrix.mul_apply,Fin.sum_univ_two,show 3*a=a+(a+a) by omega,pow_add]
  all_goals
    apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;>
      simp [O,B,G,C,Matrix.mul_apply,Fin.sum_univ_two]
end
end Selected
