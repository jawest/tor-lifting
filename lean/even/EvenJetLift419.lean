import EvenComplete419

namespace EvenJetLift419
open OddJetOrders419 EvenCut419 EvenVisible419 EvenPrecision419 EvenComplete419
universe u
variable {k : Type u} [Field k] {N m i p e : ℕ}
variable {x y z : B k N}

/-- The actual quotient map of truncated polynomial rings. -/
def reduce (k : Type u) [Field k] (hm : N≤m) : B k m →+* B k N :=
  Ideal.Quotient.lift _ (mk k N) (by
    intro f hf
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ((pow_dvd_pow Polynomial.X hm).trans (Ideal.mem_span_singleton.mp hf))))

theorem reduce_cut (hm : N≤m) (f : PowerSeries k) :
    reduce k hm (cut k m f)=cut k N f := by
  change mk k N (PowerSeries.trunc m f) = mk k N (PowerSeries.trunc N f)
  rw [jet_poly_eq]
  intro j hj
  rw [PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,if_pos hj,if_pos (lt_of_lt_of_le hj hm)]

def JetLift (x y z : B k N) (i : ℕ) (hm : N≤m) :=
  ∃ a b c : B k m, reduce k hm a=x ∧ reduce k hm b=y ∧ reduce k hm c=z ∧ a*b=c^(2*i)

theorem finite_iff (hm : N≤m) : JetLift x y z i hm ↔ Lifts x y z i m := by
  constructor
  · rintro ⟨a,b,c,hx,hy,hz,eq⟩
    obtain ⟨f,rfl⟩ := representative a
    obtain ⟨g,rfl⟩ := representative b
    obtain ⟨h,rfl⟩ := representative c
    rw [reduce_cut] at hx hy hz
    refine ⟨f,g,h,hx,hy,hz,(cut_eq _ _).mp ?_⟩
    rw [map_mul,map_pow,eq]
  rintro ⟨f,g,h,hx,hy,hz,eq⟩
  refine ⟨cut k m f,cut k m g,cut k m h,?_,?_,?_,?_⟩
  · rw [reduce_cut,hx]
  · rw [reduce_cut,hy]
  · rw [reduce_cut,hz]
  rw [←map_mul,←map_pow,cut_eq]
  exact eq

theorem exact_cutoff (jet : x*y=z^(2*i)) (data : Measure jet p e) (hm : N≤m) :
    JetLift x y z i hm ↔ e=p ∨ m≤N+e :=
  (finite_iff hm).trans ((EvenComplete419.recover jet data).2.2.1 m)

/-- Lifting once as far as the content bound already forces a full formal arc. -/
theorem arc_iff (jet : x*y=z^(2*i)) (data : Measure jet p e) :
    Formal x y z i ↔ JetLift x y z i (Nat.le_add_right N p) := by
  have h := EvenComplete419.recover jet data
  have := h.1
  rw [h.2.1,exact_cutoff jet data];omega

#print axioms EvenJetLift419.reduce
#print axioms EvenJetLift419.reduce_cut
#print axioms EvenJetLift419.JetLift
#print axioms EvenJetLift419.finite_iff
#print axioms EvenJetLift419.exact_cutoff
#print axioms EvenJetLift419.arc_iff
end EvenJetLift419
