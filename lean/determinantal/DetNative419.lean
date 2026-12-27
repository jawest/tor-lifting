import DetBase419
import DetResolution419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

variable (A : Matrix ι ι R) (f : hypersurface A.det →+* B)
abbrev torOne := ((change f).leftDerived 1).obj (presented A)
abbrev sh (D : Type) [CommRing D] := HomologicalComplex.shortComplexFunctor'
  (ModuleCat D) (ComplexShape.down ℕ) 2 1 0
def via (D : Type) [CommRing D] : (HomologicalComplex.homologyFunctor
    (ModuleCat D) (ComplexShape.down ℕ) 1) ≅ sh D ⋙ ShortComplex.homologyFunctor (ModuleCat D) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq'; rfl) (by simp)
variable [IsDomain R]


def model (h : A.det≠0) := (sh B).obj (((change f).mapHomologicalComplex (ComplexShape.down ℕ)).obj (resolution A h).complex)

def baseIso (h : A.det≠0) (Y : Matrix ι ι B) (eq : (A.map (red A.det)).map f=Y) (d : Y.det=0) :
    model A f h ≅ pair Y d := by
  refine ShortComplex.isoMk (ciso f ι) (ciso f ι) (ciso f ι) ?_ ?_
  · change (ciso f ι).hom ≫ action Y.adjugate = (change f).map ((resolution A h).complex.d 2 1) ≫ (ciso f ι).hom
    have e : (resolution A h).complex.d 2 1=action (A.adjugate.map (red A.det)) :=
      ChainComplex.of_d (fun _ => Space ι (hypersurface A.det)) (diff A) (square A h) 1
    have E : (A.adjugate.map (red A.det)).map f=Y.adjugate := by
      rw [←eq]
      exact (congrArg (fun m => Matrix.map m f) ((red A.det).map_adjugate A)).trans
        (f.map_adjugate (A.map (red A.det)))
    rw [e,natural,E]
  · change (ciso f ι).hom ≫ action Y = (change f).map ((resolution A h).complex.d 1 0) ≫ (ciso f ι).hom
    have e : (resolution A h).complex.d 1 0=action (A.map (red A.det)) :=
      ChainComplex.of_d (fun _ => Space ι (hypersurface A.det)) (diff A) (square A h) 0
    rw [e,natural,eq]

def compareTor (h : A.det≠0) (Y : Matrix ι ι B) (eq : (A.map (red A.det)).map f=Y) (d : Y.det=0) :
    torOne A f ≅ (pair Y d).homology :=
  (resolution A h).isoLeftDerivedObj (change f) 1 ≪≫ (via B).app (((change f).mapHomologicalComplex (ComplexShape.down ℕ)).obj (resolution A h).complex) ≪≫
    ShortComplex.homologyMapIso (baseIso A f h Y eq d)
end Det419
