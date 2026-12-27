import AToricSymThreshold419
namespace AToricSymEvenControls419
open AToricSymTests419 AToricJetSpecialize419 AToricSymH1419 AToricHomologyTest419
open AToricSymDepth419 AToricSymThreshold419

def quartic : Bounds := ⟨1,2,1,2,by decide,by decide,by decide,by decide,by decide,by decide⟩
def sextic : Bounds := ⟨2,2,1,1,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem quartic_controls (k : Type*) [Field k] :
    quartic.m=4 ∧ quartic.n=6 ∧
    finiteZeroLift k quartic 8 ∧ ¬ finiteZeroLift k quartic 9 ∧
    ¬ kills (t k quartic.n) (mapOnScaleTor k quartic 0 1) ∧
    kills (t k quartic.n ^ 2) (mapOnScaleTor k quartic 0 1) ∧
    kills (1 : J quartic k) (mapOnScaleTor k quartic 1 1) := by
  refine ⟨rfl,rfl,(finiteZeroLift_iff k quartic 8).mpr (by decide),
    fun h => (by decide : ¬ 9≤2*quartic.b) ((finiteZeroLift_iff k quartic 9).mp h),?_,?_,?_⟩
  · intro h
    have e := (zero_threshold k quartic 1).mp (by simpa only [pow_one] using h)
    exact (by decide : ¬ quartic.r+quartic.e≤1) e
  · exact (zero_threshold k quartic 2).mpr (by decide)
  · simpa only [pow_zero] using (unit_threshold k quartic 0).mpr (by decide)

theorem sextic_controls (k : Type*) [Field k] :
    sextic.m=6 ∧ sextic.n=7 ∧
    ¬ kills (t k sextic.n ^ 2) (mapOnScaleTor k sextic 0 1) ∧
    kills (t k sextic.n ^ 3) (mapOnScaleTor k sextic 0 1) ∧
    ¬ kills (t k sextic.n) (mapOnScaleTor k sextic 1 1) ∧
    kills (t k sextic.n ^ 2) (mapOnScaleTor k sextic 1 1) := by
  refine ⟨rfl,rfl,?_,(zero_threshold k sextic 3).mpr (by decide),?_,
    (unit_threshold k sextic 2).mpr (by decide)⟩
  · intro h
    exact (by decide : ¬ sextic.r+sextic.e≤2) ((zero_threshold k sextic 2).mp h)
  · intro h
    have e := (unit_threshold k sextic 1).mp (by simpa only [pow_one] using h)
    exact (by decide : ¬ sextic.r≤1) e

#print axioms quartic_controls
#print axioms sextic_controls
end AToricSymEvenControls419
