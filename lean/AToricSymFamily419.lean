import AToricSymSame419
import AToricSymFormalArc419

namespace AToricSymFamily419
open CategoryTheory AToricSymTests419 AToricSymH1419 AToricSymSame419
universe u
variable (k : Type u) [Field k] (p : Bounds)

/-- Across type-A cones with a symmetric noncentral pair of ideals, a pair of jets with identical individual Tor groups
    has a different first Tor arrow and opposite formal arc liftability. -/
theorem family :
    (∀ n : ℕ,
      Nonempty ((Arrow.mk (mapOnScaleTor k p 0 n)).left ≅
        (Arrow.mk (mapOnScaleTor k p 1 n)).left) ∧
      Nonempty ((Arrow.mk (mapOnScaleTor k p 0 n)).right ≅
        (Arrow.mk (mapOnScaleTor k p 1 n)).right)) ∧
    IsEmpty (Arrow.mk (mapOnScaleTor k p 0 1) ≅ Arrow.mk (mapOnScaleTor k p 1 1)) ∧
    (¬ AToricSymFormalArc419.formalArc k p 0) ∧ AToricSymFormalArc419.formalArc k p 1 :=
  ⟨fun n => ⟨⟨srcIndividual k p n⟩,⟨tgtIndividual k p n⟩⟩,
    tor_arrows_noniso k p,AToricSymFormalArc419.zero_nonarc k p,AToricSymFormalArc419.unit_arc k p⟩

#print axioms family
end AToricSymFamily419
