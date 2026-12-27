import AToricTransport419
import Mathlib.Tactic.LinearCombination

namespace AToricAdjacentChain419

open CategoryTheory CategoryTheory.Limits AToricScalar419
universe u
variable {D : Type u} [CommRing D]
variable (x y a b z : D)

noncomputable def dif (n : ℕ) : F D ⟶ F D :=
  if n%2=0 then matrix (-a) (-y) x b else matrix b y (-x) (-a)

theorem dif_square (h : x*y=a*b) (n : ℕ) :
    dif x y a b (n+1) ≫ dif x y a b n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  by_cases hn : n%2=0
  · have hn' : (n+1)%2≠0 := by omega
    simp only [dif,hn,hn',if_true,if_false]
    apply Prod.ext
    · change -a*(b*p.1+y*p.2) + -y*(-x*p.1+-a*p.2) = 0
      linear_combination p.1*h
    · change x*(b*p.1+y*p.2) + b*(-x*p.1+-a*p.2) = 0
      linear_combination p.2*h
  · have hn' : (n+1)%2=0 := by omega
    simp only [dif,hn,hn',if_true,if_false]
    apply Prod.ext
    · change b*(-a*p.1+-y*p.2) + y*(x*p.1+b*p.2) = 0
      linear_combination p.1*h
    · change -x*(-a*p.1+-y*p.2) + -a*(x*p.1+b*p.2) = 0
      linear_combination p.2*h

noncomputable def chain (h : x*y=a*b) : ChainComplex (ModuleCat D) ℕ :=
  ChainComplex.of (fun _ => F D) (dif x y a b) (dif_square x y a b h)

noncomputable def dg (z : D) (n : ℕ) : F D ⟶ F D :=
  if n%2=0 then matrix 1 0 0 z else matrix z 0 0 1

noncomputable def dgRev (z : D) (n : ℕ) : F D ⟶ F D :=
  if n%2=0 then matrix z 0 0 1 else matrix 1 0 0 z

theorem adjacent_inc_comm (n : ℕ) :
    dg z (n+1) ≫ dif x y a (z*b) n = dif x y (z*a) b n ≫ dg z n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  by_cases hn : n%2=0
  · have hn' : (n+1)%2≠0 := by omega
    simp only [dg,dif,hn,hn',if_true,if_false]
    apply Prod.ext <;> simp [matrix] <;> ring
  · have hn' : (n+1)%2=0 := by omega
    simp only [dg,dif,hn,hn',if_true,if_false]
    apply Prod.ext <;> simp [matrix] <;> ring

theorem adjacent_z_comm (n : ℕ) :
    dgRev z (n+1) ≫ dif x y (z*a) b n = dif x y a (z*b) n ≫ dgRev z n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  by_cases hn : n%2=0
  · have hn' : (n+1)%2≠0 := by omega
    simp only [dgRev,dif,hn,hn',if_true,if_false]
    apply Prod.ext <;> simp [matrix] <;> ring
  · have hn' : (n+1)%2=0 := by omega
    simp only [dgRev,dif,hn,hn',if_true,if_false]
    apply Prod.ext <;> simp [matrix] <;> ring

private theorem hcomm (h : x*y=a*(z*b)) : x*y=(z*a)*b := by
  rw [h]
  ring

noncomputable def inc (h : x*y=a*(z*b)) :
    chain x y (z*a) b (hcomm x y a b z h) ⟶ chain x y a (z*b) h :=
  ChainComplex.ofHom _ _ _ _ _ _ (dg z) (adjacent_inc_comm x y a b z)

noncomputable def reverse (h : x*y=a*(z*b)) :
    chain x y a (z*b) h ⟶ chain x y (z*a) b (hcomm x y a b z h) :=
  ChainComplex.ofHom _ _ _ _ _ _ (dgRev z) (adjacent_z_comm x y a b z)

@[simp] theorem composites (h : x*y=a*(z*b)) (n : ℕ) :
    (inc x y a b z h ≫ reverse x y a b z h).f n = matrix z 0 0 z ∧
    (reverse x y a b z h ≫ inc x y a b z h).f n = matrix z 0 0 z := by
  constructor <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro p <;>
    by_cases hn : n%2=0 <;>
    apply Prod.ext <;> simp [inc,reverse,dg,dgRev,hn,matrix]
  all_goals rfl

variable {B : Type u} [CommRing B] (f : D →+* B)

theorem extend_inc_coordinate (h : x*y=a*(z*b)) (n : ℕ) :
    (ModuleCat.extendScalars f).map ((inc x y a b z h).f n) ≫ (ciso f).hom =
      (ciso f).hom ≫ dg (f z) n := by
  by_cases hn : n%2=0
  · simpa [inc,dg,hn] using extend_diag f 1 z
  · simpa [inc,dg,hn] using extend_diag f z 1

theorem extend_reverse_coordinate (h : x*y=a*(z*b)) (n : ℕ) :
    (ModuleCat.extendScalars f).map ((reverse x y a b z h).f n) ≫ (ciso f).hom =
      (ciso f).hom ≫ dgRev (f z) n := by
  by_cases hn : n%2=0
  · simpa [reverse,dgRev,hn] using extend_diag f z 1
  · simpa [reverse,dgRev,hn] using extend_diag f 1 z

#print axioms dif_square
#print axioms adjacent_inc_comm
#print axioms adjacent_z_comm
#print axioms inc
#print axioms reverse
#print axioms composites
#print axioms extend_inc_coordinate
#print axioms extend_reverse_coordinate
end AToricAdjacentChain419
