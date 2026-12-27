import EvenMiddle419
import AToricPlateauVal419
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.GeomSum

namespace EvenCut419
open OddJetOrders419 PowerSeries
universe u
variable {k : Type u} [Field k] {N : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)

theorem jet_poly_eq (p q : Polynomial k) :
    mk k N p = mk k N q ↔ ∀ j<N, p.coeff j=q.coeff j := by
  rw [OddJetOrders419.mk,Ideal.Quotient.eq,Ideal.mem_span_singleton,Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_sub,sub_eq_zero]

noncomputable def cut (k : Type u) [Field k] (N : ℕ) : PowerSeries k →+* B k N where
  toFun x := mk k N (trunc N x)
  map_zero' := by rw [trunc_zero,map_zero]
  map_one' := by
    rw [←map_one (mk k N),jet_poly_eq]
    intro j hj
    rw [coeff_trunc,if_pos hj,←Polynomial.coeff_coe,Polynomial.coe_one]
  map_add' x y := by rw [trunc_add,map_add]
  map_mul' x y := by
    rw [←map_mul,jet_poly_eq]
    intro j hj
    rw [coeff_trunc,if_pos hj,coeff_mul_eq_coeff_trunc_mul_trunc x y hj,
      ←Polynomial.coe_mul,Polynomial.coeff_coe]

theorem cut_poly (p : Polynomial k) : cut k N p=mk k N p := by
  change mk k N (trunc _ _)=_
  rw [jet_poly_eq]
  intro j hj
  rw [coeff_trunc,if_pos hj,Polynomial.coeff_coe]

theorem cut_X : cut k N T=t k N := by
  simpa only [Polynomial.coe_X] using cut_poly (N:=N) (Polynomial.X : Polynomial k)

theorem cut_eq (x y : PowerSeries k) : cut k N x = cut k N y ↔ T^N ∣ x-y := by
  change mk k N (trunc N x)=mk k N (trunc N y) ↔ _
  rw [jet_poly_eq,X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero,coeff_trunc]
  exact forall_congr' fun j => forall_congr' fun hj => by simp only [if_pos hj]

theorem cut_dvd {d : ℕ} (hd : d≤N) (x : PowerSeries k) :
    t k N^d ∣ cut k N x ↔ T^d ∣ x := by
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective y
    change mk k N p=y at hp
    have h : cut k N x=cut k N (T^d*p) := by rw [map_mul,map_pow,cut_X,cut_poly,hp,e]
    have f := (pow_dvd_pow T hd).trans ((cut_eq x _).mp h)
    exact (dvd_sub_left (dvd_mul_right (T^d) (p:PowerSeries k))).mp f
  · intro h
    simpa only [map_pow,cut_X] using map_dvd (cut k N) h

#print axioms cut_eq
#print axioms cut_dvd
end EvenCut419

