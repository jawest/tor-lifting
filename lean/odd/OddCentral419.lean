import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace OddCentral419
universe u
variable {R : Type u} [CommRing R]
abbrev M (R : Type u) := Matrix (Fin 2) (Fin 2) R

def above (p X Y Z : R) : M R := !![-p,-p*Y;p*X,p*Z]
def aboveAdj (p X Y Z : R) : M R := !![p*Z,p*Y;-p*X,-p]
def below (p X Y Z : R) : M R := !![-p*Z,-p*Y;p*X,p]
def belowAdj (p X Y Z : R) : M R := !![p,p*Y;-p*X,-p*Z]
def diag (a b : R) : M R := !![a,0;0,b]
def lower (X : R) : M R := !![1,0;X,1]
def upper (Y : R) : M R := !![1,Y;0,1]

macro "mcalc" : tactic => `(tactic| (
  apply Matrix.ext;
  intro i j;
  fin_cases i <;> fin_cases j <;>
    simp [above,aboveAdj,below,belowAdj,diag,lower,upper,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.one_apply] <;> ring))

theorem lower_inv (X : R) : lower X * lower (-X) = 1 := by mcalc
theorem upper_inv (Y : R) : upper Y * upper (-Y) = 1 := by mcalc

theorem above_d1 (p X Y Z : R) :
    lower X * above p X Y Z * upper (-Y) = diag (-p) (p*(Z-X*Y)) := by mcalc

theorem above_d2 (p X Y Z : R) :
    upper Y * aboveAdj p X Y Z * lower (-X) = diag (p*(Z-X*Y)) (-p) := by mcalc

theorem below_d1 (p X Y Z : R) :
    upper Y * below p X Y Z * lower (-X) = diag (-(p*(Z-X*Y))) p := by mcalc

theorem below_d2 (p X Y Z : R) :
    lower X * belowAdj p X Y Z * upper (-Y) = diag p (-(p*(Z-X*Y))) := by mcalc

theorem inclusion_d1 (p X Y : R) :
    upper Y * diag p 1 * lower (-X) = !![p-X*Y,Y;-X,1] := by mcalc

structure AlternatingIso (A C D E : M R) where
  even : M R
  evenInv : M R
  odd : M R
  oddInv : M R
  even_l : even * evenInv = 1
  even_r : evenInv * even = 1
  odd_l : odd * oddInv = 1
  odd_r : oddInv * odd = 1
  comp1 : even * A * oddInv = D
  comp2 : odd * C * evenInv = E

def above_plateau (p X Y Z : R) (h : p*(Z-X*Y)=0) :
    AlternatingIso (above p X Y Z) (aboveAdj p X Y Z) (diag (-p) 0) (diag 0 (-p)) where
  even := lower X
  evenInv := lower (-X)
  odd := upper Y
  oddInv := upper (-Y)
  even_l := lower_inv X
  even_r := by simpa only [neg_neg] using lower_inv (-X)
  odd_l := upper_inv Y
  odd_r := by simpa only [neg_neg] using upper_inv (-Y)
  comp1 := by rw [above_d1,h]
  comp2 := by rw [above_d2,h]

def below_plateau (p X Y Z : R) (h : p*(Z-X*Y)=0) :
    AlternatingIso (below p X Y Z) (belowAdj p X Y Z) (diag 0 p) (diag p 0) where
  even := upper Y
  evenInv := upper (-Y)
  odd := lower X
  oddInv := lower (-X)
  even_l := upper_inv Y
  even_r := by simpa only [neg_neg] using upper_inv (-Y)
  odd_l := lower_inv X
  odd_r := by simpa only [neg_neg] using lower_inv (-X)
  comp1 := by rw [below_d1,h,neg_zero]
  comp2 := by rw [below_d2,h,neg_zero]

#print axioms above_d1
#print axioms above_d2
#print axioms below_d1
#print axioms below_d2
#print axioms inclusion_d1
#print axioms above_plateau
#print axioms below_plateau
end OddCentral419
