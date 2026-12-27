import DRQuot
import DRSpan
import DRLift

namespace SmithJet
open CategoryTheory PowerSeries
noncomputable section
variable {B R : Type} [CommRing B] [CommRing R] {N m n r : ℕ} {a : ℕ → ℕ} {t : B}
variable {S : ShortComplex (ModuleCat.{0} B)}

/-- Smith coordinates for the evaluated first segment, including the transported
signed generator span. The latter is not assumed to be a product of ideals. -/
structure Frame (S : ShortComplex (ModuleCat.{0} B)) (t : B) (N m n r : ℕ) (a : ℕ → ℕ) where
  hm : r<m
  hn : r<n
  pad : ∀ i, m ≤ i → a i=N
  coord : S.X₂ ≃ₗ[B] (Fin n → B)
  cycles : ∀ v, S.g v=0 ↔ ∀ i, t^(a i.val)*coord v i=0
  span : ∀ v, (∃ w, S.f w=v) ↔ coord v ∈ cofs (smith m n t a) r

def Frame.diag (d : Frame S t N m n r a) (c : ChainRing t N) (h : Valid N r a) :
    Diag S t N r n a where
  coord := d.coord
  cycles := d.cycles
  bounds := fun v => (d.span v).trans (cofs_iff h.asc c.nil d.hm d.hn _)

def computed (s : Segment R) (ρ : R →+* B) (d : Frame (s.row ρ) t N m n r a)
    (c : ChainRing t N) (h : Valid N r a) :
    s.tor ρ ≃ₗ[B] Blocks t n (len N r a) :=
  (s.compare ρ).toLinearEquiv.trans ((d.diag c h).iso c h)

theorem ann (c : ChainRing t N) {l : ℕ} (hl : l≤N) (p : ℕ) :
    (∀ v : cyc t l, t^p • v=0) ↔ l≤p := by
  let mk := (Ideal.span {t^l} : Ideal B).mkQ
  constructor
  · intro hh
    have h1 := hh (mk 1)
    rw [←map_smul,smul_eq_mul,mul_one] at h1
    have di : t^l ∣ t^p := Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp h1)
    by_contra! hn
    have eq : t^(N-l)*t^l=0 := by rw [←pow_add,Nat.sub_add_cancel hl,c.nil]
    have h0 := mul_dvd_mul_left (t^(N-l)) di
    rw [eq,zero_dvd_iff,←pow_add,c.strict] at h0
    omega
  intro h v
  obtain ⟨w,rfl⟩ := (Ideal.span {t^l} : Ideal B).mkQ_surjective v
  rw [←map_smul,smul_eq_mul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr
    (dvd_mul_of_dvd_left (pow_dvd_pow _ h) w))

theorem content_test (N : ℕ) (t : B) (asc : Monotone a) (nil : t^N=0)
    (hm : r<m) (hn : r<n) (p : ℕ) (hp : p≤N) (c : ChainRing t N) :
    (∀ (I : Fin r → Fin m) (J : Fin r → Fin n), Function.Injective I →
      Function.Injective J → t^p ∣ ((smith m n t a).submatrix I J).det) ↔ p≤content N r a := by
  constructor
  · intro h
    have e := h _ _ (start_inj hm.le) (start_inj hn.le)
    rw [aligned (start hm.le) (start hn.le) (start_inj hn.le) (fun _ => rfl)] at e
    change t^p ∣ t^(∑ i : Fin r,a i.val) at e
    rw [start_sum] at e
    apply le_min hp
    by_contra nn
    have h0 := mul_dvd_mul_left (t^(N-p)) e
    rw [←pow_add,Nat.sub_add_cancel hp,nil,zero_dvd_iff,←pow_add,c.strict] at h0
    omega
  intro h I J _ hj
  exact dvd_trans (pow_dvd_pow _ (le_min_iff.mp h).2) (minordiv asc I J hj)

variable {k : Type} [Field k]
theorem detector (s : Segment R) (ρ : R →+* ModT k N)
    (d : Frame (s.row ρ) (cut N (X:k⟦X⟧)) N m n r a) (h : Valid N r a) :
    Nonempty (s.tor ρ ≃ₗ[ModT k N] Blocks (cut N (X:k⟦X⟧)) n (len N r a)) ∧
    Monotone (len N r a) ∧
    (∀ (j : Fin n) p, (∀ v : cyc (cut N (X:k⟦X⟧)) (len N r a j.val),
      cut N (X:k⟦X⟧) ^ p • v=0) ↔ len N r a j.val≤p) ∧
    (Arc k N m n r a ↔ len N r a r=content N r a) ∧
    (∀ p, Lifts k N m n r a p ↔ len N r a r=content N r a ∨ p≤bound N r a) ∧
    (m<n → len N r a (n-1)=content N r a) := by
  refine ⟨⟨computed s ρ d (truncation k N) h⟩,h.ordered,?_,arc_test k d.hm d.hn h,
    finite_test k d.hm d.hn h,?_⟩
  · intro j p
    apply ann (truncation k N)
    have := h.cap j.val
    unfold len beta
    omega
  intro lt
  have := d.hm
  exact h.rectangle (by omega) (d.pad _ (by omega))
end
end SmithJet
