import SLMain
open PowerSeries
open scoped Classical
namespace Slope
noncomputable section
variable {k I : Type} [Field k] {N M : ℕ} {R : I → I → Prop}
variable {A : I → Point k} {p : I → Data k}

theorem of_arc {x : k⟦X⟧} (h : Lift N R A 0) : Lift N R A x := by
  obtain ⟨D,n,z⟩ := h
  exact ⟨D,n,fun i j r => dvd_trans (dvd_zero _) (z i j r)⟩

theorem common {u v b : k⟦X⟧} {i j : ℕ} {t : Bool} :
    wedge (vec i t u b) (vec j t v b) = 0 := by
  cases t <;> simp [vec,wedge] <;> ring

/-- The high-precision digit assignment produces an exact representative
by discarding all digits beyond N, including arbitrary invisible arrows. -/
theorem promote (repr : Pres N A p) (h : Lift N R A (X^(3*N-2))) : Lift N R A 0 := by
  obtain ⟨f,ok,eq⟩ := assign (required repr h)
  let c (i : I) := PowerSeries.mk (fun d => if d<N then (f i d).2 else 0)
  let D (i : I) : Point k :=
    if (p i).a < N then vec (p i).a (p i).tag (p i).u (c i) else (0,0)
  refine ⟨D,?_,?_⟩
  · intro i
    apply Close.trans _ (repr i).symm
    unfold D
    split
    · apply alter
      rw [digits]
      intro d lt
      simp only [c,coeff_mk,if_pos (show d<N by omega),ok i d lt]
      rfl
    exact invisible _ (by omega)
  intro i j r
  by_cases hi : (p i).a<N
  · by_cases hj : (p j).a<N
    · have e (d : ℕ) (hd : d<N) : f i d=f j d := eq i j ⟨r,hi,hj⟩ d
        (by unfold weight;omega)
      have ti : (f i 0).1 = (p i).tag := congrArg Prod.fst (ok i 0 (by unfold weight;omega))
      have tj : (f j 0).1 = (p j).tag := congrArg Prod.fst (ok j 0 (by unfold weight;omega))
      have tag := ti.symm.trans ((congrArg Prod.fst (e 0 (by omega))).trans tj)
      have slopes : c i = c j := by
        apply PowerSeries.ext
        intro d
        by_cases lt : d<N
        · simp [c,lt,e d lt]
        simp [c,lt]
      simp only [D,if_pos hi,if_pos hj,tag,slopes,common,dvd_zero]
    simp [D,hj,wedge]
  simp [D,hi,wedge]

theorem horizon (N : ℕ) (R : I → I → Prop) (A : I → Point k) :
    Lift N R A 0 ↔ Lift N R A (X^(3*N-2)) := by
  obtain ⟨p,pr,_⟩ := cover N A
  exact ⟨of_arc,promote pr⟩

def Cost (N : ℕ) (R : I → I → Prop) (p : I → Data k) (m : ℕ) :=
  ∃ i j, ∃ (path : ∃ h, Reach N R (weight p) h i j)
        (diff : ∃ d, Conflict N (weight p) (code p) i j d), m=Nat.find diff+Nat.find path

theorem last (repr : Pres N A p) (h : ∃ m, Cost N R p m) :
    Lift N R A (X^M) ↔ M ≤ Nat.find h := by
  rw [finite repr]
  constructor
  · intro good
    obtain ⟨i,j,path,diff,eq⟩ := Nat.find_spec h
    rw [eq]
    exact good i j path diff
  intro small i j path diff
  exact small.trans (Nat.find_min' h ⟨i,j,path,diff,rfl⟩)

theorem arc_iff (repr : Pres N A p) : Lift N R A 0 ↔ ¬ ∃ m, Cost N R p m := by
  constructor
  · intro arc h
    have := (last (M:=Nat.find h + 1) repr h).mp (of_arc arc)
    omega
  intro h
  rw [horizon,finite repr]
  exact fun i j path diff => (h ⟨_,i,j,path,diff,rfl⟩).elim
end
end Slope
