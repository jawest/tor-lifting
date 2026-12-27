import DetAnswer419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

open AToricJetSpecialize419 AToricPlateauRing419
variable (k : Type) [Field k] (N : ℕ) (a : ι → ℕ)
local notation "J" => D k N
local notation "τ" => t k N


omit [DecidableEq ι] [Fintype ι] in
theorem kill {T : ModuleCat J} {p : ι} (l : ι → ℕ) (top : ∀i,l i ≤ l p)
    (f : T ≅ blocks k N l) (r : J) :
    (∀v : T, r • v = 0) ↔ τ^(l p) ∣ r := by
  let L := relations k N l
  let m := L.mkQ
  have lem (v : ι → J) : r • m v = 0 ↔ ∀ i, τ^(l i) ∣ r*v i := by
    rw [←map_smul]
    exact Submodule.Quotient.mk_eq_zero L
  constructor
  · intro h
    have b : r • m (fun _ => 1)=0 := by
      simpa only [map_smul,CategoryTheory.Iso.inv_hom_id_apply,map_zero]
        using congrArg f.hom (h (f.inv (m (fun _ => 1))))
    simpa using (lem _).mp b p
  · intro h v
    obtain ⟨x,hx⟩ := L.mkQ_surjective (f.hom v)
    have b : r • m x = 0 := (lem x).mpr fun i =>
      dvd_mul_of_dvd_left ((pow_dvd_pow _ (top i)).trans h) _
    change r • L.mkQ x=0 at b
    rw [hx] at b
    simpa only [map_smul,CategoryTheory.Iso.hom_inv_id_apply,map_zero] using congrArg f.inv b

variable (Y : Matrix ι ι (D k N)) (d : Y.det=0)

theorem intrinsic [Nonempty ι]
    (smith : ∃ (b : ι → ℕ) (U V : (Matrix ι ι J)ˣ),
        Y=U.val*diagJet k N b*V.val ∧ ∀i,b i≤N) :
    arc k N Y ↔ ∀ r : J, (∀v : Tor k N Y d,r • v=0) → r ∈ minors Y := by
  obtain ⟨b,U,V,e,cap⟩ := smith
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have top : ∀i,b i≤b p := fun i => hp i (Finset.mem_univ i)
  obtain ⟨⟨f⟩,m,test,_⟩ := answer k N b Y d U V e cap top
  rw [test]
  constructor
  · intro h r w
    obtain ⟨z,rfl⟩ := (kill k N _ m f r).mp w
    exact Ideal.mul_mem_right _ _ h
  · exact fun h => h _ ((kill k N _ m f _).mpr dvd_rfl)
theorem exact_test [Nonempty ι]
    (smith : ∃ (b : ι → ℕ) (U V : (Matrix ι ι J)ˣ),
        Y=U.val*diagJet k N b*V.val ∧ ∀i,b i≤N) :
    arc k N Y ↔ ∀ r : J, (∀v : Tor k N Y d,r • v=0) ↔ r ∈ minors Y := by
  rw [intrinsic k N Y d smith]
  refine ⟨fun h r => ⟨h r,?_⟩,fun h r => (h r).mp⟩
  obtain ⟨b,U,V,e,cap⟩ := smith
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have top : ∀i,b i≤b p := fun i => hp i (Finset.mem_univ i)
  obtain ⟨⟨f⟩,m,_⟩ := answer k N b Y d U V e cap top
  rw [kill k N _ m f,content k N b Y U V e top,Ideal.mem_span_singleton]
  have z := Finset.sum_erase_add Finset.univ b (Finset.mem_univ p)
  have c := cap p
  exact dvd_trans (pow_dvd_pow _ (by unfold len;omega))
end Det419
