import OddDiagram419
import OddEndpoint419
namespace EvenMiddle419
open OddCentral419 OddDiagram419
universe u
variable {R : Type u} [CommRing R]

def square (x y z : R) : M R := !![-z,-y;x,z]
def squareAdj (x y z : R) : M R := !![z,y;-x,-z]
def positive (p X Y Z : R) : M R := !![p,p*Y;p*X,p*Z]
def positiveAdj (p X Y Z : R) : M R := !![p*Z,-p*Y;-p*X,p]
def rot : M R := !![0,1;-1,0]
def rotInv : M R := !![0,-1;1,0]

macro "pmcalc" : tactic => `(tactic| (
  apply Matrix.ext;
  intro i j;
  fin_cases i <;> fin_cases j <;>
    simp [square,squareAdj,positive,positiveAdj,rot,rotInv,diag,lower,upper,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> ring))

theorem rotLeft : (rot : M R)*rotInv=1 := by pmcalc
theorem rotRight : (rotInv : M R)*rot=1 := by pmcalc

theorem rotate_to_x (x y z : R) :
    rot*square x y z=!![x,z;z,y] ∧ squareAdj x y z*rotInv=!![y,-z;-z,x] := by
  constructor <;> pmcalc

def pivot_x (x y z U V : R) (hz : z=x*U) (hy : y=x*V) :
    AlternatingIso (square x y z) (squareAdj x y z) (positive x U U V) (positiveAdj x U U V) where
  even := rot
  evenInv := rotInv
  odd := 1
  oddInv := 1
  even_l := rotLeft
  even_r := rotRight
  odd_l := Matrix.one_mul 1
  odd_r := Matrix.one_mul 1
  comp1 := by rw [Matrix.mul_one,(rotate_to_x x y z).1,hz,hy,positive]
  comp2 := by rw [Matrix.one_mul,(rotate_to_x x y z).2,hz,hy,positiveAdj,neg_mul]

theorem reduce_first (p X Y Z : R) :
    lower (-X)*positive p X Y Z*upper (-Y)=diag p (p*(Z-X*Y)) := by pmcalc
theorem reduce_second (p X Y Z : R) :
    upper Y*positiveAdj p X Y Z*lower X=diag (p*(Z-X*Y)) p := by pmcalc

def positive_diagonal (p X Y Z : R) :
    AlternatingIso (positive p X Y Z) (positiveAdj p X Y Z)
      (diag p (p*(Z-X*Y))) (diag (p*(Z-X*Y)) p) where
  even := lower (-X)
  evenInv := lower X
  odd := upper Y
  oddInv := upper (-Y)
  even_l := by simpa only [neg_neg] using lower_inv (-X)
  even_r := lower_inv X
  odd_l := upper_inv Y
  odd_r := by simpa only [neg_neg] using upper_inv (-Y)
  comp1 := reduce_first p X Y Z
  comp2 := reduce_second p X Y Z

def middle_even_diagonal (x y z U V : R) (hz : z=x*U) (hy : y=x*V) :
    AlternatingIso (square x y z) (squareAdj x y z)
      (diag x (x*(V-U*U))) (diag (x*(V-U*U)) x) :=
  trans (pivot_x x y z U V hz hy) (positive_diagonal x U U V)

#print axioms rotate_to_x
#print axioms middle_even_diagonal

theorem middle_residual_x (x y z U V : R) (hz : z=x*U) (hy : y=x*V) :
    x*(x*(V-U*U))=x*y-z^2 := by rw [hz,hy]; ring

theorem rotate_to_y (x y z : R) :
    square x y z * rot=!![y,-z;-z,x] ∧ rotInv*squareAdj x y z=!![x,z;z,y] := by
  constructor <;> pmcalc

def pivot_y (x y z U V : R) (hz : z=y*U) (hx : x=y*V) :
    AlternatingIso (square x y z) (squareAdj x y z)
      (positive y (-U) (-U) V) (positiveAdj y (-U) (-U) V) where
  even := 1
  evenInv := 1
  odd := rotInv
  oddInv := rot
  even_l := Matrix.one_mul 1
  even_r := Matrix.one_mul 1
  odd_l := rotRight
  odd_r := rotLeft
  comp1 := by
    rw [Matrix.one_mul,(rotate_to_y x y z).1,hz,hx,positive,mul_neg]
  comp2 := by
    rw [Matrix.mul_one,(rotate_to_y x y z).2,hz,hx,positiveAdj,mul_neg,neg_mul,neg_neg]

def middle_even_diagonal_y (x y z U V : R) (hz : z=y*U) (hx : x=y*V) :
    AlternatingIso (square x y z) (squareAdj x y z)
      (diag y (y*(V-U*U))) (diag (y*(V-U*U)) y) := by
  have e := trans (pivot_y x y z U V hz hx) (positive_diagonal y (-U) (-U) V)
  simpa only [neg_mul_neg] using e

theorem middle_residual_y (x y z U V : R) (hz : z=y*U) (hx : x=y*V) :
    y*(y*(V-U*U))=x*y-z^2 := by rw [hz,hx]; ring

#print axioms middle_residual_x
#print axioms rotate_to_y
#print axioms middle_even_diagonal_y
#print axioms middle_residual_y
end EvenMiddle419
