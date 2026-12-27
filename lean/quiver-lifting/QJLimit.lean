import QJRank
import RSCapacity
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N M : ℕ} (q : Shape V E)

def Enabled (r : E → ℕ) (e : E) := 0 < q.dim (q.dst e) ∧ 0 < q.dim (q.src e) ∧ 0 < r e
def Live (r : E → ℕ) := ∃ e f, q.src e = q.dst f ∧ Enabled q r e ∧ Enabled q r f
def Effective (r : E → ℕ) (e : E) :=
  Active q r e ∧ (0 < r e → q.src e = q.dst e → 2*(r e+1) ≤ q.dim (q.src e))

variable {r : E → ℕ} {A : Rep q k} {x : k⟦X⟧}

theorem disabled (e : E) (off : ¬ Enabled q r e)
    (h : Minors 0 (r e+1) (A e)) : A e = 0 := by
  apply Matrix.ext; intro j l
  have zero : r e = 0 := Nat.eq_zero_of_not_pos fun p =>
    off ⟨Nat.zero_lt_of_lt j.isLt,Nat.zero_lt_of_lt l.isLt,p⟩
  rw [zero] at h
  have f : 0 ∣ ((A e).submatrix (fun _ : Fin 1 => j) (fun _ : Fin 1 => l)).det :=
    h (fun _ => j) (fun _ => l)
  rw [zero_dvd_iff,det_fin_one] at f
  exact f

theorem paths_off (off : ¬ Live q r) (s : ∀ e, Minors 0 (r e+1) (A e)) : Paths q A 0 := by
  rintro v ⟨⟨e,he⟩,i⟩ ⟨⟨f,hf⟩,j⟩
  rw [zero_dvd_iff,mul_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : Enabled q r e
  · have n : ¬ Enabled q r f := fun j => off ⟨e,f,he.trans hf.symm,h,j⟩
    simp [incoming,disabled q f n (s f)]
  simp [outgoing,disabled q e h (s e)]

theorem minor_capacity {e f : E} (h : q.src e = q.dst f)
    (p : Paths q A 0) {a b : ℕ}
    (ha : ¬ Minors 0 a (A e)) (hb : ¬ Minors 0 b (A f)) :
    a+b ≤ q.dim (q.src e) := by
  have hc (v : V) (hv : q.dst f = v) :
      ¬ Minors 0 b ((incoming q A v).submatrix id (col q hv)) := by
    subst v; exact hb
  apply RankSeq.capacity (A e) ((incoming q A (q.src e)).submatrix id (col q h.symm))
    _ ha (hc _ _)
  exact Matrix.ext fun i j => zero_dvd_iff.mp
    (p (q.src e) (row q (e:=e) rfl i) (col q h.symm j))

theorem redundant {e : E} (off : ¬ Effective q r e) (p : Paths q A 0) :
    Minors 0 (r e+1) (A e) := by
  by_cases h : Active q r e
  · by_contra bad
    apply off
    exact ⟨h,fun _ eq => by simpa [two_mul] using minor_capacity q eq p bad bad⟩
  exact inactive q _ h A _

theorem small_of_lift
    (enough : ∀ e, Effective q r e → (r e+1)*(N-1)<M)
    (rest : ∀ e, ¬Effective q r e → ∃ B, Near N B (A e) ∧ Minors 0 (r e+1) B)
    (h : Small q N r A (X^M)) : Small q N r A 0 := by
  intro e
  by_cases on : Effective q r e
  · obtain ⟨D,d,m⟩ := h e
    obtain ⟨B,b,g⟩ := RankSeq.large D m (enough e on)
    exact ⟨B,(near_iff _ _).mpr (((near_iff _ _).mp b).trans ((near_iff _ _).mp d)),g⟩
  exact rest e on

theorem envelope [Fintype E] (high : Live q r → 2*N-1 ≤ M)
    (enough : ∀ e, Effective q r e → (r e+1)*(N-1)<M) :
    Together q N r A 0 ↔ Together q N r A (X^M) := by
  constructor
  · rintro ⟨D,d,g,u⟩
    exact ⟨D,d,fun i I J => dvd_trans (dvd_zero _) (g i I J),
      fun i j l => dvd_trans (dvd_zero _) (u i j l)⟩
  rw [split]
  rintro ⟨loc,h⟩
  by_cases live : Live q r
  · have z := (local_limit q A (high live)).mpr loc
    obtain ⟨D,d,p⟩ := local_to_global q A z
    exact (split q _ _ _).mpr ⟨z,small_of_lift q enough
      (fun e off => ⟨_,d e,redundant q off p⟩) h⟩
  have rest (e : E) (off : ¬Effective q r e) : ∃ B, Near N B (A e) ∧ Minors 0 (r e+1) B := by
    by_cases act : Active q r e
    · exfalso
      apply off
      refine ⟨act,fun pos loop => ?_⟩
      have en : Enabled q r e := ⟨by have := act.1;omega,by have := act.2;omega,by omega⟩
      exact (live ⟨e,e,loop,en,en⟩).elim
    exact ⟨A e,(near_iff _ _).mpr rfl,inactive q e act A _⟩
  choose D d g using small_of_lift q enough rest h
  exact ⟨D,d,g,paths_off q live g⟩
end
end QuiverJet
