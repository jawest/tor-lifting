import AToricShears419

namespace AToricMixedShear419
open CategoryTheory AToricScalar419 AToricShears419
universe u
variable {D : Type u} [CommRing D] (z r cx cy : D)
noncomputable def diffTarget (n : ℕ) : F D ⟶ F D :=
  if n%2=0 then matrix (-z) (-(cy*(z*r))) (cx*(z*r)) 0
  else matrix 0 (cy*(z*r)) (-(cx*(z*r))) (-z)
noncomputable def diffSource (n : ℕ) : F D ⟶ F D :=
  if n%2=0 then matrix 0 (-(cy*(z*r))) (cx*(z*r)) z
  else matrix z (cy*(z*r)) (-(cx*(z*r))) 0
noncomputable def isoTarget (n : ℕ) : F D ≅ F D :=
  if n%2=0 then shearL (-(cx*r)) else shearU (-(cy*r))
noncomputable def isoSource (n : ℕ) : F D ≅ F D :=
  if n%2=0 then shearU (-(cy*r)) else shearL (-(cx*r))

theorem target_comm (h : z*r*r=0) (n : ℕ) :
    (isoTarget r cx cy (n+1)).hom ≫ diffTarget z r cx cy n =
      diffTarget z r 0 0 n ≫ (isoTarget r cx cy n).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  by_cases hn : n%2=0
  · have hd : (n+1)%2≠0 := by omega
    simp only [isoTarget,diffTarget,hn,hd,if_true,if_false,shearL,shearU]
    apply Prod.ext
    · change -z*(1*p.1+ -(cy*r)*p.2)+ -(cy*(z*r))*(0*p.1+1*p.2) =
        1*(-z*p.1+ -(0*(z*r))*p.2)+0*((0*(z*r))*p.1+0*p.2)
      ring
    · change (cx*(z*r))*(1*p.1+ -(cy*r)*p.2)+0*(0*p.1+1*p.2) =
        -(cx*r)*(-z*p.1+ -(0*(z*r))*p.2)+1*((0*(z*r))*p.1+0*p.2)
      linear_combination -cx*cy*p.2*h
  · have hd : (n+1)%2=0 := by omega
    simp only [isoTarget,diffTarget,hn,hd,if_true,if_false,shearL,shearU]
    apply Prod.ext
    · change 0*(1*p.1+0*p.2)+(cy*(z*r))*(-(cx*r)*p.1+1*p.2) =
        1*(0*p.1+(0*(z*r))*p.2)+ -(cy*r)*(-(0*(z*r))*p.1+(-z)*p.2)
      linear_combination -cx*cy*p.1*h
    · change -(cx*(z*r))*(1*p.1+0*p.2)+(-z)*(-(cx*r)*p.1+1*p.2) =
        0*(0*p.1+(0*(z*r))*p.2)+1*(-(0*(z*r))*p.1+(-z)*p.2)
      ring

theorem source_comm (h : z*r*r=0) (n : ℕ) :
    (isoSource r cx cy (n+1)).hom ≫ diffSource z r cx cy n =
      diffSource z r 0 0 n ≫ (isoSource r cx cy n).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  by_cases hn : n%2=0
  · have hd : (n+1)%2≠0 := by omega
    simp only [isoSource,diffSource,hn,hd,if_true,if_false,shearL,shearU]
    apply Prod.ext
    · change 0*(1*p.1+0*p.2)+(-(cy*(z*r)))*(-(cx*r)*p.1+1*p.2) =
        1*(0*p.1+(-(0*(z*r)))*p.2)+ -(cy*r)*((0*(z*r))*p.1+z*p.2)
      linear_combination cx*cy*p.1*h
    · change (cx*(z*r))*(1*p.1+0*p.2)+z*(-(cx*r)*p.1+1*p.2) =
        0*(0*p.1+(-(0*(z*r)))*p.2)+1*((0*(z*r))*p.1+z*p.2)
      ring
  · have hd : (n+1)%2=0 := by omega
    simp only [isoSource,diffSource,hn,hd,if_true,if_false,shearL,shearU]
    apply Prod.ext
    · change z*(1*p.1+ -(cy*r)*p.2)+(cy*(z*r))*(0*p.1+1*p.2) =
        1*(z*p.1+(0*(z*r))*p.2)+0*((-(0*(z*r)))*p.1+0*p.2)
      ring
    · change (-(cx*(z*r)))*(1*p.1+ -(cy*r)*p.2)+0*(0*p.1+1*p.2) =
        -(cx*r)*(z*p.1+(0*(z*r))*p.2)+1*((-(0*(z*r)))*p.1+0*p.2)
      linear_combination cx*cy*p.2*h

noncomputable def srcIso
    (s0 : ∀ n, diffSource z r 0 0 (n+1) ≫ diffSource z r 0 0 n=0)
    (s1 : ∀ n, diffSource z r cx cy (n+1) ≫ diffSource z r cx cy n=0)
    (h : z*r*r=0) :
    ChainComplex.of (fun _ => F D) (diffSource z r 0 0) s0 ≅
      ChainComplex.of (fun _ => F D) (diffSource z r cx cy) s1 :=
  HomologicalComplex.Hom.isoOfComponents (isoSource r cx cy) (by
    intro i n hi
    change n+1=i at hi
    subst i
    rw [ChainComplex.of_d,ChainComplex.of_d]
    exact source_comm z r cx cy h n)

noncomputable def tgtIso
    (s0 : ∀ n, diffTarget z r 0 0 (n+1) ≫ diffTarget z r 0 0 n=0)
    (s1 : ∀ n, diffTarget z r cx cy (n+1) ≫ diffTarget z r cx cy n=0)
    (h : z*r*r=0) :
    ChainComplex.of (fun _ => F D) (diffTarget z r 0 0) s0 ≅
      ChainComplex.of (fun _ => F D) (diffTarget z r cx cy) s1 :=
  HomologicalComplex.Hom.isoOfComponents (isoTarget r cx cy) (by
    intro i n hi
    change n+1=i at hi
    subst i
    rw [ChainComplex.of_d,ChainComplex.of_d]
    exact target_comm z r cx cy h n)

#print axioms source_comm
#print axioms target_comm
#print axioms srcIso
#print axioms tgtIso
end AToricMixedShear419
