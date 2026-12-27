import VisControls
namespace OddDerived
noncomputable section
open PowerSeries DFour DFour.Orders DFour.Odd DFour.Odd.Vis
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : NeZero (2:ZMod 3) := ⟨by decide⟩

theorem clipped {k : Type} [Field k] {n m l a b : ℕ} {x y z : k⟦X⟧}
    (hm : 0<m) (ox : DJet.Val x l) (ln : l<n) (oz : Tr n a z) (oy : Tr n b y) (j : ℕ) :
    (Jacobian (m+m+1) j x y z ∧ X^(n+j) ∣ F (m+m+1) x y z) ↔
    j≤depth (m+m+1) l a b ∧ X^(n+j) ∣ F (m+m+1) x y z :=
  and_congr_left (jac_margin (by omega : 3≤m+m+1) ox ln oz oy)

theorem unequal :
    let x := (X:S3)^16
    let z := (X:S3)^3
    DJet.Val x 16 ∧ Tr 17 3 z ∧ Tr 17 17 (0:S3) ∧ depth 5 16 3 17=15 ∧
    Jacobian 5 16 x 0 z ∧ ¬ Jacobian 5 17 x 0 z ∧ DJet.Val (F 5 x 0 z) 18 ∧
    At 5 17 18 x 0 z ∧ ¬ At 5 17 19 x 0 z := by
  intro x z
  have ox : DJet.Val x 16 := DJet.Val.power _
  have oz : Tr 17 3 z := ⟨by decide,dvd_refl _,fun _ => DJet.Val.power _⟩
  have oy : Tr 17 17 (0:S3) := ⟨le_rfl,dvd_zero _,by omega⟩
  have hf : DJet.Val (F 5 x 0 z) 18 :=
    ⟨1+X^14,by rw [isUnit_iff_constantCoeff];simp,by unfold x z;rw [Odd.F];ring⟩
  have six : (↑(5+1 : ℕ):S3)=0 := by
    simpa only [map_natCast,map_zero] using congrArg (C F3)
      (show (↑(5+1:ℕ) : F3)=0 by decide)
  refine ⟨ox,oz,oy,rfl,⟨dvd_refl _,by simp,by rw [six];simp⟩,
    fun h => (by have := ox.dvd.mp h.1;omega),hf,?_,?_⟩
  · exact ⟨x,0,z,by simp,by simp,by simp,hf.dvd.mpr le_rfl⟩
  rw [show 19=17+2 by rfl,geometric (by decide : 3≤5) ox (by decide) oz oy
    (by decide : 2≤depth 5 16 3 17),hf.dvd]
  decide
end
end OddDerived
