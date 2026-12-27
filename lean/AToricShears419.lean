import AToricScalar419
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Homology.HomologicalComplex

namespace AToricShears419
open CategoryTheory AToricScalar419
universe u
variable {D : Type u} [CommRing D]

noncomputable def shearU (t : D) : F D ≅ F D where
  hom := matrix 1 t 0 1
  inv := matrix 1 (-t) 0 1
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Prod.ext <;> simp [matrix]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Prod.ext <;> simp [matrix]

noncomputable def shearL (t : D) : F D ≅ F D where
  hom := matrix 1 0 t 1
  inv := matrix 1 0 (-t) 1
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Prod.ext <;> simp [matrix]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Prod.ext <;> simp [matrix]

variable (z r : D) (c : D)

noncomputable def diffTarget (n : ℕ) : F D ⟶ F D :=
  if n%2=0 then matrix (-z) (-(c*(z*r))) (c*(z*r)) 0
  else matrix 0 (c*(z*r)) (-(c*(z*r))) (-z)
noncomputable def diffSource (n : ℕ) : F D ⟶ F D :=
  if n%2=0 then matrix 0 (-(c*(z*r))) (c*(z*r)) (z)
  else matrix (z) (c*(z*r)) (-(c*(z*r))) 0
noncomputable def isoTarget (n : ℕ) : F D ≅ F D :=
  if n%2=0 then shearL (-r) else shearU (-r)
noncomputable def isoSource (n : ℕ) : F D ≅ F D :=
  if n%2=0 then shearU (-r) else shearL (-r)

theorem isoTarget_comm (h : z*r*r=0) (n : ℕ) :
    (isoTarget r (n+1)).hom ≫ diffTarget z r 1 n =
      diffTarget z r 0 n ≫ (isoTarget r n).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  by_cases hn : n%2=0
  · have hn' : (n+1)%2 ≠ 0 := by omega
    simp only [isoTarget,diffTarget,hn,hn',if_true,if_false,shearL,shearU]
    apply Prod.ext
    · change -z*(1*p.1 + (-r)*p.2) + -(1*(z*r))*(0*p.1+1*p.2) =
        1*(-z*p.1 + -(0*(z*r))*p.2) + 0*((0*(z*r))*p.1+0*p.2)
      ring
    · change (1*(z*r))*(1*p.1+(-r)*p.2) + 0*(0*p.1+1*p.2) =
        (-r)*(-z*p.1 + -(0*(z*r))*p.2) + 1*((0*(z*r))*p.1+0*p.2)
      linear_combination -p.2*h
  · have hn' : (n+1)%2 = 0 := by omega
    simp only [isoTarget,diffTarget,hn,hn',if_true,if_false,shearL,shearU]
    apply Prod.ext
    · change 0*(1*p.1+0*p.2)+(1*(z*r))*((-r)*p.1+1*p.2) =
        1*(0*p.1+(0*(z*r))*p.2)+(-r)*(-(0*(z*r))*p.1+(-z)*p.2)
      linear_combination -p.1*h
    · change -(1*(z*r))*(1*p.1+0*p.2)+(-z)*((-r)*p.1+1*p.2) =
        0*(0*p.1+(0*(z*r))*p.2)+1*(-(0*(z*r))*p.1+(-z)*p.2)
      ring

theorem isoSource_comm (h : z*r*r=0) (n : ℕ) :
    (isoSource r (n+1)).hom ≫ diffSource z r 1 n =
      diffSource z r 0 n ≫ (isoSource r n).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  by_cases hn : n%2=0
  · have hn' : (n+1)%2 ≠ 0 := by omega
    simp only [isoSource,diffSource,hn,hn',if_true,if_false,shearL,shearU]
    apply Prod.ext
    · change 0*(1*p.1+0*p.2)+(-(1*(z*r)))*((-r)*p.1+1*p.2) =
        1*(0*p.1+(-(0*(z*r)))*p.2)+(-r)*((0*(z*r))*p.1+z*p.2)
      linear_combination p.1*h
    · change (1*(z*r))*(1*p.1+0*p.2)+z*((-r)*p.1+1*p.2) =
        0*(0*p.1+(-(0*(z*r)))*p.2)+1*((0*(z*r))*p.1+z*p.2)
      ring
  · have hn' : (n+1)%2 = 0 := by omega
    simp only [isoSource,diffSource,hn,hn',if_true,if_false,shearL,shearU]
    apply Prod.ext
    · change z*(1*p.1+(-r)*p.2)+(1*(z*r))*(0*p.1+1*p.2) =
        1*(z*p.1+(0*(z*r))*p.2)+0*((-(0*(z*r)))*p.1+0*p.2)
      ring
    · change (-(1*(z*r)))*(1*p.1+(-r)*p.2)+0*(0*p.1+1*p.2) =
        (-r)*(z*p.1+(0*(z*r))*p.2)+1*((-(0*(z*r)))*p.1+0*p.2)
      linear_combination p.2*h

variable (sqT0 : ∀ n, diffTarget z r 0 (n+1) ≫ diffTarget z r 0 n = 0)
variable (sqT1 : ∀ n, diffTarget z r 1 (n+1) ≫ diffTarget z r 1 n = 0)
variable (sqS0 : ∀ n, diffSource z r 0 (n+1) ≫ diffSource z r 0 n = 0)
variable (sqS1 : ∀ n, diffSource z r 1 (n+1) ≫ diffSource z r 1 n = 0)

noncomputable def targets_iso (h : z*r*r=0) :
    ChainComplex.of (fun _ => F D) (diffTarget z r 0) sqT0 ≅
    ChainComplex.of (fun _ => F D) (diffTarget z r 1) sqT1 :=
  HomologicalComplex.Hom.isoOfComponents (isoTarget r) (by
    intro i n hi
    change n+1=i at hi
    subst i
    rw [ChainComplex.of_d,ChainComplex.of_d]
    exact isoTarget_comm z r h n)

noncomputable def sources_iso (h : z*r*r=0) :
    ChainComplex.of (fun _ => F D) (diffSource z r 0) sqS0 ≅
    ChainComplex.of (fun _ => F D) (diffSource z r 1) sqS1 :=
  HomologicalComplex.Hom.isoOfComponents (isoSource r) (by
    intro i n hi
    change n+1=i at hi
    subst i
    rw [ChainComplex.of_d,ChainComplex.of_d]
    exact isoSource_comm z r h n)

#print axioms isoTarget_comm
#print axioms isoSource_comm
#print axioms targets_iso
#print axioms sources_iso
end AToricShears419
