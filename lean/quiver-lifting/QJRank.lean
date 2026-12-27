import QJVertex
import RSFormula
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N M : ℕ} (q : Shape V E)

def Small (N : ℕ) (r : E → ℕ) (A : Rep q k) (x : k⟦X⟧) :=
  ∀ e, ∃ B, Near N B (A e) ∧ Minors x (r e + 1) B

def Together (N : ℕ) (r : E → ℕ) (A : Rep q k) (x : k⟦X⟧) :=
  ∃ D : Rep q k, (∀ e, Near N (D e) (A e)) ∧ (∀ e, Minors x (r e + 1) (D e)) ∧
    Paths q D x

theorem split (r : E → ℕ) (A : Rep q k) (x : k⟦X⟧) :
    Together q N r A x ↔ Local q N A x ∧ Small q N r A x := by
  constructor
  · rintro ⟨D,d,g,e⟩
    exact ⟨global_to_local q d e,fun i => ⟨_,d i,g i⟩⟩
  rintro ⟨loc,small⟩
  obtain ⟨D,d,p⟩ := local_to_global q A loc
  choose B b g using small
  choose P L Q R h t u using fun i => RankSeq.trim (D i) (B i)
    (((near_iff _ _).mp (b i)).trans ((near_iff _ _).mp (d i)).symm)
  refine ⟨fun i => P i * D i,?_,?_,?_⟩
  · exact fun i => (near_iff _ _).mpr ((u i).trans ((near_iff _ _).mp (d i)))
  · intro i
    change Minors x _ (P i * D i)
    rw [t i]
    exact ((g i).left _).right _
  · exact preserve q (outgoing q D) (incoming q D) P Q _
      (fun _ => rfl) h p

theorem local_arc (A : Rep q k) :
    Local q N A 0 ↔ ∀ v, Arc N (outgoing q A v) (incoming q A v) := by
  constructor
  · intro h v
    obtain ⟨L,R,l,r,p⟩ := h v
    exact ⟨L,R,l,r,Matrix.ext fun i j => zero_dvd_iff.mp (p i j)⟩
  intro h v
  obtain ⟨L,R,l,r,p⟩ := h v
  exact ⟨L,R,l,r,fun i j => by rw [p]; exact dvd_zero _⟩

theorem local_limit [Fintype E] (A : Rep q k) (hi : 2*N-1 ≤ M) :
    Local q N A 0 ↔ Local q N A (X^M) := by
  classical
  rw [local_arc]
  exact forall_congr' fun _ => arc_iff hi

def Active (r : E → ℕ) (e : E) := r e < q.dim (q.dst e) ∧ r e < q.dim (q.src e)
def Profile (N : ℕ) (r : E → ℕ) (A : Rep q k) (a : E → ℕ → ℕ) :=
  ∀ e, Active q r e → Nonempty (Normal (a e) (red N (A e))) ∧ SmithJet.Valid N (r e) (a e)

variable {r : E → ℕ} {A : Rep q k} {a : E → ℕ → ℕ}
theorem inactive (i : E) (h : ¬ Active q r i) (D : Rep q k) (x : k⟦X⟧) :
    Minors x (r i + 1) (D i) := by
  refine from_inj ?_
  intro I J iI iJ
  apply (h ?_).elim
  exact ⟨by simpa [AtV] using Fintype.card_le_of_injective I iI,
    by simpa [AtV] using Fintype.card_le_of_injective J iJ⟩

theorem numeric (data : Profile q N r A a) (M : ℕ) :
    Together q N r A (X^M) ↔
      (∀ v, Lift N M (outgoing q A v) (incoming q A v)) ∧
      ∀ i, Active q r i → a i (r i) < N → M ≤ SmithJet.pref (a i) (r i+1) := by
  rw [split]
  refine and_congr Iff.rfl ?_
  constructor
  · intro small i act vis
    obtain ⟨⟨s⟩,h⟩ := data i act
    obtain ⟨B,d,g⟩ := small i
    exact s.upper h ((near_iff _ _).mp d) act.1 act.2 vis g
  intro g i
  by_cases act : Active q r i
  · obtain ⟨⟨s⟩,h⟩ := data i act
    rcases (h.cap (r i)).eq_or_lt with eq|lt
    · obtain ⟨B,d,b⟩ := s.ordinary h eq
      exact ⟨B,(near_iff _ _).mpr d,fun I J => dvd_trans (dvd_zero _) (b I J)⟩
    · exact ⟨A i,(near_iff _ _).mpr rfl,s.lower h rfl (g i act lt)⟩
  exact ⟨A i,(near_iff _ _).mpr rfl,inactive q i act A _⟩

theorem formal (data : Profile q N r A a) :
    Together q N r A 0 ↔
      (∀ v, Arc N (outgoing q A v) (incoming q A v)) ∧
      ∀ i, Active q r i → a i (r i) = N := by
  rw [split,local_arc]
  apply and_congr_right'
  constructor
  · intro small i act
    obtain ⟨⟨s⟩,h⟩ := data i act
    obtain ⟨B,d,g⟩ := small i
    by_contra ne
    have bad := s.upper h ((near_iff _ _).mp d) act.1 act.2
      (lt_of_le_of_ne (h.cap _) ne) (p:=SmithJet.pref (a i) (r i+1)+1)
      (fun I J => dvd_trans (dvd_zero _) (g I J))
    omega
  intro g i
  by_cases act : Active q r i
  · obtain ⟨⟨s⟩,h⟩ := data i act
    obtain ⟨B,d,b⟩ := s.ordinary h (g i act)
    exact ⟨B,(near_iff _ _).mpr d,b⟩
  exact ⟨A i,(near_iff _ _).mpr rfl,inactive q i act A _⟩
end
end QuiverJet
