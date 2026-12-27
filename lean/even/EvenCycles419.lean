import EvenCut419
namespace EvenCycles419
open Matrix hiding diag
open OddCentral419 OddDiagram419 OddJetOrders419 OddEndpoint419 EvenMiddle419
universe u
variable {R : Type u} [CommRing R] {A C D E : M R}

/-- Every cycle becomes a boundary after multiplying by c. -/
def Kills (A C : M R) (c : R) : Prop :=
  ∀ v : Fin 2 → R, A *ᵥ v=0 → ∃ w : Fin 2 → R, C *ᵥ w=c • v

theorem back (f : AlternatingIso A C D E) (c : R) (h : Kills D E c) : Kills A C c := by
  intro v hv
  have hd : D *ᵥ f.odd *ᵥ v=0 := by
    simp only [←f.comp1,←mulVec_mulVec]
    rw [mulVec_mulVec _ f.oddInv f.odd,f.odd_r,one_mulVec,hv,mulVec_zero]
  obtain ⟨w,hw⟩ := h _ hd
  refine ⟨f.evenInv *ᵥ w,?_⟩
  have e := congrArg (fun t => f.oddInv *ᵥ t) hw
  simp only [←f.comp2,←mulVec_mulVec] at e
  rw [mulVec_mulVec _ f.oddInv f.odd,f.odd_r,one_mulVec,Matrix.mulVec_smul,
    mulVec_mulVec _ f.oddInv f.odd,f.odd_r,one_mulVec] at e
  exact e

theorem transfer (f : AlternatingIso A C D E) (c : R) :
    Kills A C c ↔ Kills D E c := ⟨back (symm f) c,back f c⟩

theorem diagonal (a b c : R) :
    Kills (diag a b) (diag b a) c ↔
    ∀ x y : R, a*x=0 → b*y=0 → (b ∣ c*x) ∧ (a ∣ c*y) := by
  constructor
  · intro h x y hx hy
    obtain ⟨w,e⟩ := h ![x,y] (by
      funext i;fin_cases i <;> simp [diag,mulVec,dotProduct,Fin.sum_univ_two,hx,hy])
    refine ⟨⟨w 0,?_⟩,⟨w 1,?_⟩⟩
    · simpa [diag,mulVec,dotProduct,Fin.sum_univ_two] using (congrFun e 0).symm
    · simpa [diag,mulVec,dotProduct,Fin.sum_univ_two] using (congrFun e 1).symm
  intro h v hv
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩⟩ := h (v 0) (v 1)
    (by simpa [diag,mulVec,dotProduct,Fin.sum_univ_two] using congrFun hv 0)
    (by simpa [diag,mulVec,dotProduct,Fin.sum_univ_two] using congrFun hv 1)
  refine ⟨![u,w],?_⟩
  funext i;fin_cases i <;> simp [diag,mulVec,dotProduct,Fin.sum_univ_two,hu,hw]

theorem unit_dvd (a b : R) (u : Rˣ) : a*↑u ∣ b ↔ a ∣ b := by
  constructor
  · exact fun h => (dvd_mul_right _ _).trans h
  rintro ⟨c,rfl⟩
  refine ⟨↑(u⁻¹)*c,?_⟩
  rw [←mul_assoc,mul_assoc a,Units.mul_inv,mul_one]

variable {k : Type u} [Field k] {N : ℕ}
local notation "τ" => t k N
local notation "J" => B k N

theorem diag_order {a b : ℕ} (ha : a≤N) (hb : b≤N) (u v : Jˣ) (l : ℕ) :
    Kills (diag (τ^a*↑u) (τ^b*↑v)) (diag (τ^b*↑v) (τ^a*↑u)) (τ^l) ↔ a+b-N≤l := by
  rw [diagonal,←diagonal_exponent k N a b l ha hb,endpointKilled]
  have g (c x : J) (w : Jˣ) : c*↑w*x=0 ↔ c*x=0 := by
    rw [show c*↑w*x=c*x*↑w by ring,unit_cancel_zero]
  simp only [g,unit_dvd]

#print axioms transfer
#print axioms diag_order
end EvenCycles419

