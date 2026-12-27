import EvenCapped419
import EvenPresentation419

namespace EvenComplete419
open OddCentral419 OddJetOrders419 EvenMiddle419 EvenCut419 EvenCycles419
open EvenOrder419 EvenPrecision419 EvenSide419 EvenVisible419 EvenRead419
universe u
variable {k : Type u} [Field k] {N i v : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "S" => PowerSeries k
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N

open EvenAllCases419 EvenCapped419 EvenTor419

variable {x y z : B k N} (jet : x*y=z^(2*i)) {e : ℕ}

/-- Same entry tests and same native Tor maps as Reading. Content is read
through N, since all powers divide a zero entry. -/
def Measure (v e : ℕ) : Prop :=
  Cap (square x y (z^i)) v ∧ (∀ l, Vanishes x y z jet l ↔ e≤l)

theorem agrees (hv : v<N) : Measure jet v e ↔ Reading jet v e := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨fun n => ?_,h⟩
    rw [all_content m n];omega
  rintro ⟨m,h⟩
  exact ⟨⟨hv.le,fun n _ => m n⟩,h⟩

theorem detect : ∃ e, Measure jet (least x y z i) e ∧ Profile x y z i (least x y z i) e := by
  obtain ⟨d,p,_⟩ := canonical jet
  exact ⟨d,⟨cap x y z i,fun l => (native_iff jet l).trans (p.2.1 l)⟩,p⟩

theorem identify (m : Measure jet v e) : v=least x y z i ∧ Profile x y z i v e := by
  obtain ⟨a,h,p⟩ := detect jet
  have u := cap_unique m.1 h.1
  have eq : e=a := le_antisymm ((m.2 a).mp ((h.2 _).mpr le_rfl))
    ((h.2 e).mp ((m.2 _).mpr le_rfl))
  exact ⟨u,by rw [u,eq];exact p⟩

/-- Recover the formal test, the finite test at every requested precision
and the exact determinant margin for any choice of representatives. -/
theorem recover (m : Measure jet v e) :
    e≤v ∧ (Formal x y z i ↔ e=v) ∧
    (∀ n, Lifts x y z i n ↔ e=v ∨ n≤N+e) ∧
    ∀ f g h : S, π f=x → π g=y → π h=z →
      ∀ d≤v, T^(N+d) ∣ f*g-h^(2*i) ↔ d≤e :=
  let p := (identify jet m).2
  ⟨p.1,p.2.2⟩

theorem test (h : Cap (square x y (z^i)) v) :
    (Formal x y z i ↔ v=0 ∨ ¬Vanishes x y z jet (v-1)) ∧
    ∀ d, Lifts x y z i (N+d) ↔ min d v=0 ∨ ¬Vanishes x y z jet (min d v-1) := by
  obtain ⟨a,m,p⟩ := detect jet
  rw [cap_unique h m.1]
  have he := p.1
  constructor
  · rw [p.2.2.1,m.2];omega
  intro d
  rw [p.2.2.2.1,m.2];omega

theorem zero_edge {z : J} (w : z^i=0) (j : (0:J)*0=z^(2*i)) :
    Measure j N N ∧ Formal 0 0 z i ∧ ∀ v e, ¬Reading j v e := by
  have p := zero_profile w
  have h (n : ℕ) : Content (square (0:J) 0 (z^i)) (τ^n) := by
    rw [content_iff,w];simp
  refine ⟨⟨⟨le_rfl,fun n hn => iff_of_true (h n) hn⟩,
    fun l => (native_iff j l).trans (p.2.1 l)⟩,p.2.2.1.mpr rfl,?_⟩
  intro v e g
  have := (g.1 (v+1)).mp (h _)
  omega

open EvenPresentation419

theorem replace {D E : M J}
    (r : Retract (square x y (z^i)) (squareAdj x y (z^i)) D E)
    (p : Retract D E (square x y (z^i)) (squareAdj x y (z^i))) :
    Measure jet v e ↔ Cap D v ∧ ∀ n, Kills D E (τ^n) ↔ e≤n := by
  have a (s) : Content (square x y (z^i)) s ↔ Content D s :=
    ⟨content_back _ _ _ _ r.g_out r.gf_zero s,content_back _ _ _ _ p.g_out p.gf_zero s⟩
  have b (l) : Vanishes x y z jet l ↔ Kills D E (τ^l) :=
    (native_iff jet _).trans ⟨powers p _,powers r _⟩
  simp only [Measure,Cap,a,b]

#print axioms agrees
#print axioms detect
#print axioms recover
#print axioms test
#print axioms zero_edge
#print axioms replace
end EvenComplete419
