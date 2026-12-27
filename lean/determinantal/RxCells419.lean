import DetNative419
noncomputable section
namespace Rect419
open CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {R B : Type} [CommRing R] [CommRing B]

abbrev I := Fin 2
abbrev J := Fin 3
abbrev Idx := I × J × J
abbrev Mat (A : Type) := Matrix I J A
abbrev vec (A : Type) := J → A

def mat {α β : Type} [Fintype β] (A : Matrix α β R) : Det419.Space β R ⟶ Det419.Space α R :=
  ModuleCat.ofHom { toFun := A.mulVec
                    map_add' := by intros;apply mulVec_add
                    map_smul' := by intros;apply mulVec_smul }

def edge (A : Mat R) (i : I) (j k : J) : vec R :=
  A i j • Pi.single k 1 - A i k • Pi.single j 1

def rel (A : Mat R) : Matrix J Idx R :=
  fun l p => edge A p.1 p.2.1 p.2.2 l

abbrev Bnd (A : Mat R) : Submodule R (vec R) := LinearMap.range (mat (rel A)).hom

theorem onEdge (A : Mat R) (i : I) (j k : J) : edge A i j k ∈ Bnd A := by
  refine ⟨Pi.single (i,j,k) 1,?_⟩
  change rel A *ᵥ Pi.single (i,j,k) 1=_
  rw [mulVec_single_one];rfl

theorem byEdges (A : Mat R) (L : Submodule R (vec R)) (h : ∀i j k,edge A i j k ∈ L) :
    Bnd A ≤ L := by
  rintro _ ⟨w,rfl⟩
  change rel A *ᵥ w ∈ L
  have r : rel A *ᵥ w = ∑ p : Idx, w p • edge A p.1 p.2.1 p.2.2 := by
    funext l;rw [Finset.sum_apply]
    simp [mulVec, dotProduct,rel,mul_comm]
  rw [r]
  exact L.sum_mem fun p _ => L.smul_mem _ (h _ _ _)

def Small (A : Mat R) : Prop := ∀i s j k,A i j*A s k=A i k*A s j

theorem edge_apply (A : Mat R) (i : I) (j k : J) (s : I) :
    (A *ᵥ edge A i j k) s = A i j * A s k - A i k * A s j := by
  rw [edge,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_single_one,mulVec_single_one];rfl

theorem cycles (A : Mat R) (d : Small A) : Bnd A ≤ LinearMap.ker (mat A).hom := by
  apply byEdges
  intro i j k
  change A *ᵥ edge A i j k = 0
  exact funext fun s => (edge_apply _ _ _ _ _).trans (sub_eq_zero.mpr (d _ _ _ _))

def pair (A : Mat R) (d : Small A) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk (mat (rel A)) (mat A) (by
    apply ModuleCat.hom_ext;apply LinearMap.ext;intro v
    exact cycles A d (show (mat (rel A)).hom v ∈ Bnd A from ⟨v,rfl⟩))

theorem map_rel (A : Mat R) (f : R →+* B) : (rel A).map f=rel (A.map f) := by
  apply Matrix.ext;intro l p
  simp [Matrix.map,rel,edge,Pi.single_apply,apply_ite f]

theorem map_edge (A : Mat R) (f : R →+* B) (i : I) (j k : J) :
    f ∘ edge A i j k = edge (A.map f) i j k :=
  funext fun l => congrFun (congrFun (map_rel A f) l) (i,j,k)

theorem map_bnd (A : Mat R) (f : R →+* B) (w : vec R) (h : w ∈ Bnd A) :
    f ∘ w ∈ Bnd (A.map f) := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨f ∘ u,?_⟩
  change rel (A.map f) *ᵥ _ = f ∘ (rel A *ᵥ u)
  rw [←map_rel];exact funext fun j => (f.map_mulVec (rel A) u j).symm
end Rect419
