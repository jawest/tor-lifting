import OddLengthSeven419

namespace OddDiagram419
open OddCentral419 OddLengthSeven419 OddThreshold419
universe u
variable {R : Type u} [CommRing R]
variable {A C D E F G : M R}

def symm (e : AlternatingIso A C D E) : AlternatingIso D E A C where
  even := e.evenInv
  evenInv := e.even
  odd := e.oddInv
  oddInv := e.odd
  even_l := e.even_r
  even_r := e.even_l
  odd_l := e.odd_r
  odd_r := e.odd_l
  comp1 := by
    calc
      e.evenInv * D * e.odd = e.evenInv * (e.even * A * e.oddInv) * e.odd := by rw [e.comp1]
      _ = (e.evenInv*e.even) * A * (e.oddInv*e.odd) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [e.even_r,e.odd_r,Matrix.one_mul,Matrix.mul_one]
  comp2 := by
    calc
      e.oddInv * E * e.even = e.oddInv * (e.odd * C * e.evenInv) * e.even := by rw [e.comp2]
      _ = (e.oddInv*e.odd) * C * (e.evenInv*e.even) := by simp only [Matrix.mul_assoc]
      _ = C := by rw [e.odd_r,e.even_r,Matrix.one_mul,Matrix.mul_one]

private theorem inv_product (a b aInv bInv : M R) (ha : a*aInv=1) (hb : b*bInv=1) :
    (a*b)*(bInv*aInv)=1 := by
  calc
    _ = a*(b*bInv)*aInv := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hb,Matrix.mul_one,ha]

def trans (e : AlternatingIso A C D E) (f : AlternatingIso D E F G) : AlternatingIso A C F G where
  even := f.even*e.even
  evenInv := e.evenInv*f.evenInv
  odd := f.odd*e.odd
  oddInv := e.oddInv*f.oddInv
  even_l := inv_product _ _ _ _ f.even_l e.even_l
  even_r := inv_product _ _ _ _ e.even_r f.even_r
  odd_l := inv_product _ _ _ _ f.odd_l e.odd_l
  odd_r := inv_product _ _ _ _ e.odd_r f.odd_r
  comp1 := by
    calc
      (f.even*e.even)*A*(e.oddInv*f.oddInv) =
          f.even*(e.even*A*e.oddInv)*f.oddInv := by simp only [Matrix.mul_assoc]
      _ = F := by rw [e.comp1,f.comp1]
  comp2 := by
    calc
      (f.odd*e.odd)*C*(e.evenInv*f.evenInv) =
          f.odd*(e.odd*C*e.evenInv)*f.evenInv := by simp only [Matrix.mul_assoc]
      _ = G := by rw [e.comp2,f.comp2]

def differential (a b : M R) (n : ℕ) : M R :=
  if n%2=0 then a else b

theorem all_degrees (e : AlternatingIso A C D E) (n : ℕ) :
    (if n%2=0 then e.even else e.odd) * differential A C n *
    (if (n+1)%2=0 then e.evenInv else e.oddInv) = differential D E n := by
  by_cases h : n%2=0
  · have hn : ¬(n+1)%2=0 := by omega
    simpa only [differential,h,hn,if_pos,if_neg] using e.comp1
  · have hn : (n+1)%2=0 := by omega
    simpa only [differential,h,hn,if_pos,if_neg] using e.comp2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "τ" => OddLengthSeven419.t (ZMod 2)
local notation "p" => z τ
local notation "χ" => ux τ
theorem unequal_jets_identical_periodic_fibers :
    Nonempty (AlternatingIso (above p χ (yg τ) p) (aboveAdj p χ (yg τ) p)
      (above p χ (yb τ) p) (aboveAdj p χ (yb τ) p)) ∧
    Nonempty (AlternatingIso (below p χ (yg τ) p) (belowAdj p χ (yg τ) p)
      (below p χ (yb τ) p) (belowAdj p χ (yb τ) p)) := by
  obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩⟩ := same_individual_periodic_models
  exact ⟨⟨trans a (symm b)⟩,⟨trans c (symm d)⟩⟩

#print axioms symm
#print axioms trans
#print axioms all_degrees
#print axioms unequal_jets_identical_periodic_fibers
end OddDiagram419
