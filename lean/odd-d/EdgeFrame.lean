import ShiftQuotient
import WideGeom
namespace DFour.Odd.Edge
noncomputable section
open PowerSeries Orders Shift

variable {R : Type*} [CommRing R] {t A U u : R} {a b d i l n : ℕ}
abbrev iz (z : R) := diff z (0 : R →ₗ[R] R)
abbrev my (y : R) := diff y (0 : V R →ₗ[R] V R)
abbrev ip (t : R) (i : ℕ) := frame (t^i) (0 : R →ₗ[R] R)
abbrev mp (t : R) (d : ℕ) := frame (t^d) (0 : V R →ₗ[R] V R)

structure Flat (t : R) (a b i d : ℕ) (y z u : R) : Prop where
  ieq : di y z u=(iz z : V R → V R)
  meq : dm y z u=(my y : Four R → Four R)
  ih : Presents (iz z) (ip t i) t a
  mh : Presents (my y) (mp t d) t b

theorem raw {y z u : R} (h : z*u=0) (e : z*y=0) (w : y^2=0) :
    di y z u=(iz z : V R → V R) ∧ dm y z u=(my y : Four R → Four R) := by
  constructor
  · funext v;ext <;> simp [di,iz,diff,w,sq,←mul_assoc,h]
  funext v
  change _ = ((0 : V R),y • (v.1-(0 : V R)))
  ext <;> simp [dm,h,e]

variable {K : Type*} [Field K] {y z c : K⟦X⟧}
theorem flat (va : DJet.Val z a) (vb : DJet.Val y b)
    (na : a+i=n) (nb : b+d=n) (ab : n≤a+b) (bb : n≤b+b) (zu : X^n ∣ z*c) :
    Flat (cut n X) a b i d (cut n y) (cut n z) (cut n c) := by
  have E := raw (z:=cut n z) (y:=cut n y) (u:=cut n c)
    (by rw [←map_mul,null_iff];exact zu)
    (by rw [←map_mul,null_iff];exact (va.mul vb).dvd.mpr ab)
    (by rw [sq,←map_mul,null_iff];exact (vb.mul vb).dvd.mpr bb)
  obtain ⟨A,hA,ez⟩ := va
  obtain ⟨U,hU,ey⟩ := vb
  refine ⟨E.1,E.2,?_,?_⟩
  · rw [ez,map_mul,map_pow]
    exact ann_unit (hA.map (cut n)) (ann_cut na) (ann_cut (by omega)) _
  rw [ey,map_mul,map_pow]
  exact ann_unit (hU.map (cut n)) (ann_pair (ann_cut nb)) (ann_pair (ann_cut (by omega))) _

theorem common {M : Type*} [AddCommGroup M] [Module R M]
    {p x y : R} (e : x-y=t^l*p) (v : M) :
    Agree t l (x • v) (y • v) := ⟨p • v,by rw [←sub_smul,e,mul_smul]⟩

theorem agreeV (hd : l≤n) (A B : K⟦X⟧) :
    (∀ v : V (ModT K n), Agree (cut (k:=K) n X) l (cut n A • v) (cut n B • v)) ↔ X^l ∣ A-B := by
  constructor
  · intro h;apply (scalar hd A B).mp
    simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero] using h (1,0)
  rintro ⟨w,e⟩ v
  exact common (p:=cut n w) (by rw [←map_sub,e,map_mul,map_pow]) v

theorem agreeM (hd : l≤n) (A B : K⟦X⟧) :
    (∀ v : Four (ModT K n), Agree (cut (k:=K) n X) l (cut n A • v) (cut n B • v)) ↔ X^l ∣ A-B := by
  constructor
  · intro h;apply (agreeV hd A B).mp
    intro v
    obtain ⟨w,e⟩ := h (v,0)
    exact ⟨w.1,congrArg Prod.fst e⟩
  rintro ⟨w,e⟩ v
  exact common (p:=cut n w) (by rw [←map_sub,e,map_mul,map_pow]) v

end
end DFour.Odd.Edge
#print axioms DFour.Odd.Edge.raw
#print axioms DFour.Odd.Edge.flat
#print axioms DFour.Odd.Edge.common
#print axioms DFour.Odd.Edge.agreeV
#print axioms DFour.Odd.Edge.agreeM
