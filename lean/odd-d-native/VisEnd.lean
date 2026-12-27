import VisWidth
import VisMaps
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders Shift
variable {R : Type*} [CommRing R] {x y z u t : R}

local instance nz_pair {P : Type*} [AddCommGroup P] [Module R P] [NoZeroSMulDivisors R P] :
    NoZeroSMulDivisors R (P × P) where
  eq_zero_or_eq_zero_of_smul_eq_zero := by
    intro c v h
    by_cases z : c=0
    · exact Or.inl z
    exact Or.inr (Prod.ext ((smul_eq_zero.mp (show c • v.1=0 from congrArg Prod.fst h)).resolve_left z)
      ((smul_eq_zero.mp (show c • v.2=0 from congrArg Prod.snd h)).resolve_left z))

def ShortM (x y z u t : R) := ∀ v : mh x y z u, t • v=0
theorem short_m (x y z u t : R) : ShortM x y z u t ↔ Small (md x y z u) (me x y z u) t := by
  constructor
  · intro ht v hv
    have hz := ht ((mbd x y z u).mkQ ⟨v,hv⟩)
    rw [←map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  intro ht v
  obtain ⟨w,rfl⟩ := (mbd x y z u).mkQ_surjective v
  rw [←map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ht w.val w.property

theorem me_depth (hx : t∣x) (hy : t∣y) (hu : t∣z*u) (v : Four R) :
    ∃ w, me x y z u v=t • w := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,hc⟩ := hu
  refine ⟨((a*v.1.1-c*v.1.2+z*b*v.2.1,a*v.1.2+c*v.1.1+z*b*v.2.2),
    (a*v.2.1+b*v.1.1+c*v.2.2,a*v.2.2+b*v.1.2-c*v.2.1)),?_⟩
  ext <;> simp only [me,dm,LinearMap.coe_mk,AddHom.coe_mk,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul,neg_mul,hc] <;> ring

theorem ie_depth (hx : t∣x) (hz : t∣z) (hy : t∣y) (v : V R) :
    ∃ w, e x z y v=t • w := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hz
  obtain ⟨c,rfl⟩ := hy
  exact ⟨e a b c v,by ext <;> simp [e,mat] <;> ring⟩

theorem nonzero_M (hx : x≠0) (y z u : R) : ∃ v, me x y z u v≠0 := by
  refine ⟨((1,0),0),fun e => hx ?_⟩
  simpa [me,dm] using congrArg (fun v => v.1.1) e

theorem nonzero_I (hx : x≠0) (z h : R) : ∃ v, e x z h v≠0 := by
  refine ⟨(1,0),fun eq => hx ?_⟩
  simpa [e,mat] using congrArg Prod.fst eq

theorem combine_map {S : Type*} [CommRing S] (π : R →+* S)
    (x y z u : R) (v : Four R) :
    let ρ := fun w : Four R => ((π w.1.1,π w.1.2),(π w.2.1,π w.2.2))
    ρ (md x y z u v)=md (π x) (π y) (π z) (π u) (ρ v) ∧
    ρ (me x y z u v)=me (π x) (π y) (π z) (π u) (ρ v) := by
  intro ρ;constructor <;> ext <;> simp [ρ,md,me,dm]

theorem combine_i {S : Type*} [CommRing S] (π : R →+* S)
    (x z u : R) (v : V R) :
    let ρ := fun w : V R => (π w.1,π w.2)
    ρ (d x z u v)=d (π x) (π z) (π u) (ρ v) ∧
    ρ (e x z u v)=e (π x) (π z) (π u) (ρ v) := by
  intro ρ;constructor <;> ext <;> simp [ρ,d,e,mat]
end
end DFour.Odd.Vis

namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders Shift
variable {K : Type*} [Field K] {n j : ℕ} {x y z u : K⟦X⟧}

attribute [local instance] nz_pair
def ITest (n j : ℕ) (x y z u : K⟦X⟧) :=
  ¬Short (cut n x) (cut n z) (cut n (y^2-z*u^2)) (cut n (X^j))
def MTest (n j : ℕ) (x y z u : K⟦X⟧) :=
  ¬ShortM (cut n x) (cut n y) (cut n z) (cut n u) (cut n (X^j))

set_option maxHeartbeats 800000 in
theorem Mwidth (nz : ¬X^n ∣ x) (jet : X^n ∣ x^2-z*(y^2-z*u^2))
    (hx : X^(j+1)∣x) (hy : X^(j+1)∣y) (hu : X^(j+1)∣z*u) :
    MTest n j x y z u ↔ X^(n+(j+1)) ∣ x^2-z*(y^2-z*u^2) := by
  rw [MTest,short_m]
  apply width (twice (twice (base K n))) (md x y z u) (me x y z u) _ _ _ _
    (mf x y z u) jet (nonzero_M (mt (null_iff _).mp nz) _ _ _) (me_depth hx hy hu)
  · exact fun v => (combine_map (cut n) x y z u v).1
  exact fun v => (combine_map (cut n) x y z u v).2

theorem Iwidth (nz : ¬X^n ∣ x) (jet : X^n ∣ x^2-z*(y^2-z*u^2))
    (hx : X^(j+1)∣x) (hz : X^(j+1)∣z) (hu : X^(j+1)∣y^2-z*u^2) :
    ITest n j x y z u ↔ X^(n+(j+1)) ∣ x^2-z*(y^2-z*u^2) := by
  rw [ITest,short_iff]
  apply width (twice (base K n)) (d x z (y^2-z*u^2)) (e x z (y^2-z*u^2)) _ _ _ _
    (factor x z _) jet (nonzero_I (mt (null_iff _).mp nz) _ _) (ie_depth hx hz hu)
  · exact fun v => (combine_i (cut n) x z _ v).1
  exact fun v => (combine_i (cut n) x z _ v).2
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.short_m
#print axioms DFour.Odd.Vis.me_depth
#print axioms DFour.Odd.Vis.ie_depth
#print axioms DFour.Odd.Vis.nonzero_M
#print axioms DFour.Odd.Vis.nonzero_I
#print axioms DFour.Odd.Vis.combine_map
#print axioms DFour.Odd.Vis.combine_i
#print axioms DFour.Odd.Vis.Mwidth
#print axioms DFour.Odd.Vis.Iwidth
