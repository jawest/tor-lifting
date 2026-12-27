import AToricPeriodicBundle419
import AToricTransport419
import AToricHomologyTest419
import AToricPlateauVal419
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

abbrev Space (ι R : Type) [CommRing R] := ModuleCat.of R (ι → R)
def action (A : Matrix ι ι R) : Space ι R ⟶ Space ι R := ModuleCat.ofHom {
  toFun := A.mulVec
  map_add' := by intros;apply mulVec_add
  map_smul' := by intros;apply mulVec_smul }

abbrev hypersurface (d : R) := R ⧸ Ideal.span {d}
abbrev red (d : R) : R →+* hypersurface d := Ideal.Quotient.mk _
theorem van (d : R) (x : R) : red d x=0 ↔ d∣x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem mf_exact [IsDomain R] (d : R) (hd : d ≠ 0)
    (A C : Matrix ι ι R) (ha : A*C=d • (1 : Matrix ι ι R))
    (hc : C*A=d • (1 : Matrix ι ι R)) (v : ι → hypersurface d) :
    A.map (red d) *ᵥ v = 0 ↔ ∃ w, C.map (red d) *ᵥ w = v := by
  have lift (z : ι → hypersurface d) : ∃ x, (red d) ∘ x=z := by
    choose x hx using fun i => Ideal.Quotient.mk_surjective (z i)
    exact ⟨x,funext hx⟩
  constructor
  · obtain ⟨x,rfl⟩ := lift v
    intro h
    have t (i : ι) : d ∣ (A *ᵥ x) i :=
      (van _ _).mp (((red d).map_mulVec A x i).trans (congrFun h i))
    choose y hy using t
    have e : A *ᵥ x = d • y := funext hy
    have u := congrArg (fun z => C *ᵥ z) e
    dsimp only at u
    rw [mulVec_mulVec,hc,smul_mulVec_assoc,one_mulVec,mulVec_smul] at u
    have r : C *ᵥ y=x := funext fun i => mul_left_cancel₀ hd (congrFun u.symm i)
    refine ⟨red d ∘ y, funext fun i => ?_⟩
    rw [←RingHom.map_mulVec,r];rfl
  · rintro ⟨w,rfl⟩
    obtain ⟨x,rfl⟩ := lift w
    have e : C.map (red d) *ᵥ (red d ∘ x) = red d ∘ (C *ᵥ x) :=
      funext fun i => ((red d).map_mulVec C x i).symm
    rw [e]
    funext i
    rw [←RingHom.map_mulVec,mulVec_mulVec,ha,smul_mulVec_assoc,one_mulVec]
    exact (van _ _).mpr (dvd_mul_right d (x i))

variable (A : Matrix ι ι R)
local notation "π₀" => red A.det
local notation "F" => Space ι (hypersurface A.det)

def diff (n : ℕ) : F ⟶ F :=
  if n%2=0 then action (A.map π₀) else action (A.adjugate.map π₀)

theorem exact_diff [IsDomain R] (h : A.det≠0) (n : ℕ) (v : F) :
    diff A n v=0 ↔ ∃ w, diff A (n+1) w=v := by
  by_cases hn : n%2=0
  · simp only [diff,hn,show (n+1)%2≠0 by omega, if_true,if_false]
    exact mf_exact _ h A A.adjugate A.mul_adjugate A.adjugate_mul v
  · simp only [diff,hn,show (n+1)%2=0 by omega, if_true,if_false]
    exact mf_exact _ h A.adjugate A A.adjugate_mul A.mul_adjugate v

theorem square [IsDomain R] (h : A.det≠0) (n : ℕ) :
    diff A (n+1) ≫ diff A n=0 := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun v => (exact_diff A h n _).mpr ⟨v,rfl⟩
end Det419
