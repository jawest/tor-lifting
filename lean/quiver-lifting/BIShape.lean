import QJUniform
import QJRead
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym QuiverJet
namespace Selected
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N : ℕ}

structure Pattern (q : Shape V E) where
  rel : E → E → Prop
  atVertex : ∀ {i j}, rel i j → q.src i = q.dst j

variable {q : Shape V E} (w : Pattern q)

/-- Three corners always force the fourth, equivalently a disjoint union
of complete bipartite components in the graph on the two roles. -/
def Rect := ∀ i j a b, w.rel i j → w.rel i b → w.rel a b → w.rel a j

/-- Incoming tags are neighborhoods. An outgoing tag includes the arrow
itself, keeping isolated outgoing roles apart from isolated incoming ones. -/
def expand : Shape (V × (E → Prop)) E where
  src i := (q.src i, fun a => a=i ∨ ∃ b, w.rel i b ∧ w.rel a b)
  dst j := (q.dst j, fun a => w.rel a j)
  dim v := q.dim v.1

theorem incidence (h : Rect w) (i j : E) :
    (expand w).src i = (expand w).dst j ↔ w.rel i j := by
  constructor
  · intro e
    have y : ((expand w).src i).2 i := Or.inl rfl
    rw [e] at y
    exact y
  intro r
  refine Prod.ext (w.atVertex r) (funext fun a => propext ?_)
  change (a=i ∨ ∃ b, w.rel i b ∧ w.rel a b) ↔ w.rel a j
  constructor
  · rintro (rfl|⟨b,s,t⟩)
    · exact r
    exact h i j a b r s t
  exact fun t => Or.inr ⟨j,r,t⟩

theorem rect_iff : Rect w ↔ ∃ (C : Type) (u v : E → C),
    ∀ i j, u i=v j ↔ w.rel i j := by
  constructor
  · exact fun h => ⟨_,_,_,incidence w h⟩
  rintro ⟨C,u,v,e⟩ i j a b d f g
  exact (e _ _).mp (((e _ _).mpr g).trans (((e _ _).mpr f).symm.trans ((e _ _).mpr d)))

def comp (D : Rep q k) (i j : E) (h : q.src i = q.dst j) :=
  D i * (D j).submatrix (Fin.cast (congrArg q.dim h)) id

def Relations (D : Rep q k) (x : k⟦X⟧) :=
  ∀ i j (r : w.rel i j) s t, x ∣ comp D i j (w.atVertex r) s t

def Joint (N : ℕ) (r : E → ℕ) (A : Rep q k) (x : k⟦X⟧) :=
  ∃ D : Rep q k, (∀ e, Near N (D e) (A e)) ∧ (∀ e, Minors x (r e+1) (D e)) ∧
    Relations w D x

theorem paths_iff (q : Shape V E) (A : Rep q k) (x : k⟦X⟧) :
    Paths q A x ↔ ∀ i j (eq : q.src i = q.dst j) s t, x ∣ comp A i j eq s t := by
  constructor
  · intro g i j eq s t
    exact g (q.src i) (row q (e:=i) rfl s) (col q eq.symm t)
  rintro g v ⟨⟨i,e⟩,s⟩ ⟨⟨j,f⟩,t⟩
  subst v
  exact g i j f.symm s t

theorem relations_iff (h : Rect w) (D : Rep q k) (x : k⟦X⟧) :
    Relations w D x ↔ Paths (expand w) D x := by
  rw [paths_iff]
  exact ⟨fun b i j g => b i j ((incidence w h i j).mp g),
    fun b i j g => b i j ((incidence w h i j).mpr g)⟩

theorem joint_iff (h : Rect w) (r : E → ℕ) (A : Rep q k) (x : k⟦X⟧) :
    Joint w N r A x ↔ Together (expand w) N r A x := by
  exact exists_congr fun D => and_congr_right' (and_congr_right' (relations_iff w h D x))
end
end Selected
