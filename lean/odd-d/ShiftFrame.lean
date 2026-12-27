import OddDivision
import OddDescent

namespace DFour.Odd.Shift
noncomputable section
open PowerSeries Orders
variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

def Ann (c d : R) (M : Type*) [AddCommGroup M] [Module R M] :=
  ∀ x : M, c • x=0 ↔ ∃ v : M, x=d • v

theorem ann_pair {c d : R} (h : Ann c d M) : Ann c d (M × M) := by
  rintro ⟨x,y⟩
  change (c • x,c • y)=(0,0) ↔ _
  rw [Prod.mk.injEq,h x,h y]
  exact ⟨fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩ => ⟨(a,b),Prod.ext ha hb⟩,
    fun ⟨v,hv⟩ => ⟨⟨v.1,congrArg Prod.fst hv⟩,⟨v.2,congrArg Prod.snd hv⟩⟩⟩

theorem ann_cut {k : Type*} [Field k] {l m n : ℕ} (e : l+m=n) :
    Ann (cut n (X:k⟦X⟧)^l) (cut n X^m) (ModT k n) := by
  intro v
  refine ⟨safe_cyclic e.le v,?_⟩
  rintro ⟨w,rfl⟩
  rw [← mul_smul,←pow_add,e,←map_pow,(null_iff _).mpr dvd_rfl,zero_smul]

def frame (d : R) (L : M →ₗ[R] M) : M × M →ₗ[R] M × M :=
  (d • LinearMap.fst R M M + L.comp (LinearMap.snd R M M)).prod (LinearMap.snd R M M)

def diff (c : R) (L : M →ₗ[R] M) : M × M →ₗ[R] M × M :=
  let D := c • (LinearMap.fst R M M - L.comp (LinearMap.snd R M M))
  (L.comp D).prod D

/-- Cycles and boundaries of the evaluated differential. The opposite
differential has the same image since x is zero. -/
structure Presents (D F : M →ₗ[R] M) (t : R) (l : ℕ) : Prop where
  sq : ∀ x, D (D x)=0
  cycles : ∀ x, D x=0 ↔ ∃ v, F v=x
  boundary : ∀ v, (∃ u, D u=F v) ↔ ∃ w, v=t^l • w

theorem framed {t c d : R} {l : ℕ} (L : M →ₗ[R] M) (cd : Ann c d M)
    (dc : Ann d (t^l) M) (same : ∀ v : M, (∃ x, v=c • x) ↔ ∃ w, v=t^l • w) :
    Presents (diff c L) (frame d L) t l := by
  have D (x : M × M) : diff c L x =
      (L (c • (x.1-L x.2)),c • (x.1-L x.2)) := rfl
  have F (x : M × M) : frame d L x=(d • x.1+L x.2,x.2) := rfl
  constructor
  · intro x;rw [D,D];simp
  · intro x
    rw [D]
    constructor
    · intro e
      obtain ⟨v,hv⟩ := (cd _).mp (congrArg Prod.snd e)
      exact ⟨(v,x.2),Prod.ext (sub_eq_iff_eq_add.mp hv).symm rfl⟩
    rintro ⟨v,rfl⟩
    rw [F];simp only [add_sub_cancel_right,(cd _).mpr ⟨v.1,rfl⟩,map_zero];rfl
  intro v
  constructor
  · rintro ⟨x,hx⟩
    rw [D,F,Prod.mk.injEq] at hx
    have h : d • v.1=0 := by
      rw [hx.2] at hx
      exact (add_right_cancel (hx.1.symm.trans (zero_add _).symm))
    obtain ⟨w,hw⟩ := (dc _).mp h
    obtain ⟨u,hu⟩ := (same _).mp ⟨_,hx.2.symm⟩
    exact ⟨(w,u),Prod.ext hw hu⟩
  rintro ⟨w,hw⟩
  have e := (dc _).mpr ⟨w.1,congrArg Prod.fst hw⟩
  obtain ⟨u,hu⟩ := (same v.2).mpr ⟨w.2,congrArg Prod.snd hw⟩
  refine ⟨(u,0),?_⟩
  rw [D,F];simp [e,hu]

/-- Exact criterion for a divided output of a transition on homology.
The existential quantifies over actual boundaries. -/
theorem read {D B : P →ₗ[R] P} {l m d : ℕ} {t : R}
    (h : Presents D B t l) (hd : d+m=l) (safe : Safe t d m P)
    (v w : P) :
    (∃ u, D u=B (t^d • v)-t^d • B w) ↔ Agree t m v w := by
  rw [← map_smul,←map_sub,←smul_sub,h.boundary,←hd,pow_add]
  constructor
  · rintro ⟨a,ha⟩
    have e : t^d • (v-w-t^m • a)=0 := by rw [smul_sub,ha,mul_smul,sub_self]
    obtain ⟨b,hb⟩ := safe _ e
    exact ⟨b+a,by rw [smul_add,←hb,sub_add_cancel]⟩
  rintro ⟨a,ha⟩
  exact ⟨a,by rw [ha,mul_smul]⟩

end
end DFour.Odd.Shift
namespace DFour.Odd.Shift
noncomputable section
open PowerSeries Orders
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem ann_unit {t d U : R} {l : ℕ} (hu : IsUnit U)
    (cd : Ann (t^l) d M) (dc : Ann d (t^l) M) (L : M →ₗ[R] M) :
    Presents (diff (t^l*U) L) (frame d L) t l := by
  obtain ⟨u,rfl⟩ := hu
  apply framed L _ dc
  · intro v
    constructor
    · rintro ⟨w,rfl⟩;exact ⟨_,mul_smul _ _ _⟩
    rintro ⟨w,rfl⟩
    exact ⟨(↑u⁻¹ : R) • w, by rw [←mul_smul,mul_assoc,Units.mul_inv,mul_one]⟩
  intro v
  rw [←cd v,mul_comm,mul_smul]
  constructor
  · intro h
    have e := congrArg (fun x : M => (↑u⁻¹ : R) • x) h
    simpa only [←mul_smul,←mul_assoc,Units.inv_mul,one_mul,one_smul,smul_zero] using e
  intro h
  rw [h,smul_zero]

theorem safe_pair {t : R} {d l : ℕ} (h : Safe t d l M) :
    Safe t d l (M × M) := by
  intro v hv
  obtain ⟨a,ha⟩ := h v.1 (congrArg Prod.fst hv)
  obtain ⟨b,hb⟩ := h v.2 (congrArg Prod.snd hv)
  exact ⟨(a,b),Prod.ext ha hb⟩

end
end DFour.Odd.Shift
#print axioms DFour.Odd.Shift.ann_pair
#print axioms DFour.Odd.Shift.ann_cut
#print axioms DFour.Odd.Shift.framed
#print axioms DFour.Odd.Shift.read
#print axioms DFour.Odd.Shift.ann_unit
#print axioms DFour.Odd.Shift.safe_pair
