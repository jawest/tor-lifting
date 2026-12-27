import ShiftHomology
namespace DFour.Odd.Shift
noncomputable section
open PowerSeries Orders

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {t A U a b k j L : R} {l q s : ℕ}

theorem chain_rel {x y z : M} (e : Agree t q x y) (p : Agree t q y z) :
    Agree t q x z := by
  obtain ⟨v,hv⟩ := e
  obtain ⟨w,hw⟩ := p
  exact ⟨v+w,by rw [smul_add,←hv,←hw,sub_add_sub_cancel]⟩

theorem shorter {x y : M} (e : Agree t l x y) (hle : q≤l) : Agree t q x y := by
  obtain ⟨v,hv⟩ := e
  exact ⟨t^(l-q) • v,by rw [←mul_smul,←pow_add,Nat.add_sub_of_le hle,hv]⟩

theorem moveG {x y : Four R} (e : Agree t q x y) :
    Agree t q (g a b (t^s) k x) (g a b (t^s) k y) := by
  obtain ⟨v,hv⟩ := e
  rw [sub_eq_iff_eq_add] at hv
  exact ⟨g a b (t^s) k v, by rw [hv];ext <;> simp [g] <;> ring⟩

theorem moveT {x y : Four R} (e : Agree t q x y) :
    Agree t q (tau b (t^s) j x) (tau b (t^s) j y) := by
  obtain ⟨v,hv⟩ := e
  rw [sub_eq_iff_eq_add] at hv
  exact ⟨tau b (t^s) j v, by rw [hv];ext <;> simp [tau] <;> ring⟩

/-- No intermediate matrix in the readout. Each equation compares
the raw map of cycles with a scaled candidate modulo an actual boundary. -/
def Observed (t : R) (l q s : ℕ) (A U a b : R) (v w : V R) : Prop :=
  let P := t^l
  let S := t^q
  let y := P*S*U
  let z := S^2*A
  let u := P*a
  let I := iFrame P (t^s)
  let M := mFrame S b (t^s)
  ∃ i j,
    (∃ e, dm y z u e=rawF y u (I v)-P • M i) ∧
    (∃ e, dm y z u e=rawT z (M i)-S • M j) ∧
    (∃ e, di y z u e=rawG y u (M j)-S • I w)

theorem observed_iff (d : Data t l q s A U a b k j L)
    (cmp : Computed t l q s A U a b k j) (big : q≤l) (v w : V R) :
    Observed t l q s A U a b v w ↔ Agree t q (t^s • mat 0 (-L) (-A) 0 v) w := by
  obtain ⟨_,_,_,_,rf,rt,rg⟩ := cmp
  have xx := (loop d.u d.z d.jk v 0).2.2.trans (square d.digit v).1
  rw [←xx]
  constructor
  · rintro ⟨p,m,hf,ht,hg⟩
    exact chain_rel (moveG (chain_rel (moveT ((rf _ _).mp hf))
      (shorter ((rt _ _).mp ht) big))) ((rg _ _).mp hg)
  intro eq
  exact ⟨_,_,(rf _ _).mpr ⟨0,by rw [smul_zero,sub_self]⟩,
    (rt _ _).mpr ⟨0,by rw [smul_zero,sub_self]⟩,(rg _ _).mpr eq⟩

theorem digit_iff (d : Data t l q s A U a b k j L)
    (cmp : Computed t l q s A U a b k j) (big : q≤l) (hs : s≤q)
    (safe : Safe t s (q-s) (V R)) (v w : V R) :
    Observed t l q s A U a b v (t^s • w) ↔ Agree t (q-s) (mat 0 (-L) (-A) 0 v) w := by
  rw [observed_iff d cmp big]
  unfold Agree
  rw [←smul_sub]
  have pe : t^q=t^s*t^(q-s) := by rw [←pow_add,Nat.add_sub_of_le hs]
  constructor
  · rintro ⟨p,hp⟩
    rw [pe,mul_smul] at hp
    obtain ⟨m,hm⟩ := safe (mat 0 (-L) (-A) 0 v-w-t^(q-s) • p)
      (by rw [smul_sub,hp,sub_self])
    exact ⟨m+p,by rw [smul_add,←hm,sub_add_cancel]⟩
  rintro ⟨p,hp⟩
  exact ⟨p,by rw [hp,pe,mul_smul]⟩

/-- Twice taking the divided loop on the smaller window is equivalent
to the scalar W, for arbitrary choices of the two intermediate lifts. -/
def Reads (t : R) (l q s : ℕ) (A U a b : R) (v w : V R) :=
  ∃ u, Observed t l q s A U a b v (t^s • u) ∧ Observed t l q s A U a b u (t^s • w)

theorem reads_iff (d : Data t l q s A U a b k j L)
    (cmp : Computed t l q s A U a b k j) (big : q≤l) (hs : s≤q)
    (safe : Safe t s (q-s) (V R)) (v w : V R) :
    Reads t l q s A U a b v w ↔ Agree t (q-s) ((A*L) • v) w := by
  have r := digit_iff d cmp big hs safe
  rw [←(square d.digit v).2]
  constructor
  · rintro ⟨u,p,m⟩
    obtain ⟨x,hx⟩ := (r _ _).mp p
    refine chain_rel ?_ ((r _ _).mp m)
    exact ⟨_,by rw [←map_sub,hx,map_smul]⟩
  intro eq
  exact ⟨_,(r _ _).mpr ⟨0,by rw [smul_zero,sub_self]⟩,(r _ _).mpr eq⟩

end
end DFour.Odd.Shift
#print axioms DFour.Odd.Shift.chain_rel
#print axioms DFour.Odd.Shift.shorter
#print axioms DFour.Odd.Shift.moveG
#print axioms DFour.Odd.Shift.moveT
#print axioms DFour.Odd.Shift.observed_iff
#print axioms DFour.Odd.Shift.digit_iff
#print axioms DFour.Odd.Shift.reads_iff
