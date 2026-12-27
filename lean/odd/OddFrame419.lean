import OddCentral419
import AToricScalar419

noncomputable section
namespace OddBridge419
open CategoryTheory CategoryTheory.Limits
open AToricScalar419 OddCentral419
set_option maxHeartbeats 650000

universe u
variable {R : Type u} [CommRing R]

def mat (m : M R) := matrix (m 0 0) (m 0 1) (m 1 0) (m 1 1)

theorem mat_mul (m n : M R) : mat (m*n) = mat n ≫ mat m := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((m*n) 0 0*x.1 + (m*n) 0 1*x.2), (m*n) 1 0*x.1 + (m*n) 1 1*x.2) =
    (m 0 0*(n 0 0*x.1+n 0 1*x.2)+m 0 1*(n 1 0*x.1+n 1 1*x.2),
     m 1 0*(n 0 0*x.1+n 0 1*x.2)+m 1 1*(n 1 0*x.1+n 1 1*x.2))
  apply Prod.ext <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem mat_one : mat (1 : M R) = 𝟙 (F R) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((1:R)*x.1+0*x.2,0*x.1+1*x.2) = (x.1,x.2)
  simp

def asIso (a b : M R) (l : a*b=1) (r : b*a=1) : F R ≅ F R where
  hom := mat a
  inv := mat b
  hom_inv_id := by rw [←mat_mul,r,mat_one]
  inv_hom_id := by rw [←mat_mul,l,mat_one]

theorem act_eq {d w v vi c : M R} (h : w*d*vi=c) (hi : vi*v=1) :
    mat d ≫ mat w = mat v ≫ mat c := by
  rw [←mat_mul,←mat_mul,←h,Matrix.mul_assoc (w*d),hi,Matrix.mul_one]

variable {d e a b : M R}
def basis (s : AlternatingIso d e a b) (i : ℕ) : F R ≅ F R :=
  if i%2=0 then asIso s.even s.evenInv s.even_l s.even_r
  else asIso s.odd s.oddInv s.odd_l s.odd_r

def parity (d e : M R) (i : ℕ) := if i%2=0 then mat d else mat e

theorem basis_eq (s : AlternatingIso d e a b) (i : ℕ) :
    parity d e i ≫ (basis s i).hom = (basis s (i+1)).hom ≫ parity a b i := by
  by_cases h : i%2=0
  · have h' : ¬(i+1)%2=0 := by omega
    simp only [parity,basis,h,h',if_true,if_false]
    exact act_eq s.comp1 s.odd_r
  · have h' : (i+1)%2=0 := by omega
    simp only [parity,basis,h,h',if_true,if_false]
    exact act_eq s.comp2 s.even_r

theorem inc_eq (p X Y : R) :
    mat (diag p 1) ≫ mat (upper Y) =
      mat (lower X) ≫ mat !![p-X*Y,Y;-X,1] := by
  apply act_eq (inclusion_d1 p X Y)
  simpa only [neg_neg] using lower_inv (-X)

end OddBridge419

