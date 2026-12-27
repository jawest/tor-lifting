import MSHom
open PowerSeries Matrix SmithJet TwoStep
namespace ManyStep
noncomputable section
variable {k : Type} [Field k] {F : ℕ → Type} [∀ i, Fintype (F i)] {N M d : ℕ}
variable {A : Seq F k⟦X⟧} {E : Pairs F k⟦X⟧}

def residue (N : ℕ) (A : Seq F k⟦X⟧) : Seq F (ModT k N) := fun i => red N (A i)
def reduce (N : ℕ) (E : Pairs F k⟦X⟧) : Pairs F (ModT k N) := fun i => red N (E i)

def factors (N : ℕ) (A : Seq F k⟦X⟧) (E : Pairs F k⟦X⟧) : Prop :=
  ∀ i, A i * A (i+1) = (X : k⟦X⟧)^N • E i

theorem residual_exists (h : ∀ i, High N (A i * A (i+1))) : ∃ E, factors N A E := by
  choose E e using fun i => (factor _).mp (h i)
  exact ⟨E,e⟩

theorem residual_cycle (e : factors M A E) (N : ℕ) :
    reduce N E ∈ cocycles (residue N A) := by
  intro i
  have u : A i * E (i+1) = E i * A (i+2) := by
    apply cancel (N:=M)
    rw [←Matrix.mul_smul,←Matrix.smul_mul,← e,← e,Matrix.mul_assoc]
  exact (red_mul _ _).symm.trans ((congrArg (red N) u).trans (red_mul _ _))

theorem transition {D : Seq F k⟦X⟧} {W : Pairs F k⟦X⟧}
    (e : factors N A E) (near : ∀ i, Near N (D i) (A i)) (w : factors (N+d) D W) :
    ∃ U, reduce N E = cob (residue N A) U + (cut N (X:k⟦X⟧))^d • reduce N W := by
  have kill : cut N ((X:k⟦X⟧)^N) = 0 := (null_iff _).mpr (dvd_refl _)
  choose V v using fun i => as_sub (near i)
  refine ⟨residue N V,?_⟩
  funext i
  have h := w i
  rw [v,v,shift (e i),pow_add,MulAction.mul_smul] at h
  have hw := congrArg (red N) (cancel h)
  rw [red_add,red_sub,red_smul,kill,kill_mat,add_zero,red_smul,map_pow,
    red_add,red_mul,red_mul] at hw
  exact (sub_eq_iff_eq_add.mp hw).trans (add_comm _ _)

theorem inDepth_of_lift (e : factors N A E) (h : Through N (N+d) A) :
    InDepth (cut N (X:k⟦X⟧)) (residue N A) (reduce N E) d := by
  obtain ⟨D,near,h⟩ := h
  obtain ⟨W,w⟩ := residual_exists h
  obtain ⟨U,u⟩ := transition e near w
  have eqn : residue N D = residue N A := funext fun i => (near_iff _ _).mp (near i)
  have hw := residual_cycle w N
  rw [eqn] at hw
  exact (depth_test _ _ _ _).mpr ⟨U,reduce N W,hw,u⟩

theorem limit_depth {R : Type} [CommRing R] {a : Seq F R} {x : Pairs F R}
    {t : R} (h : AmbientDepth t a x d) (N : ℕ) : AmbientDepth t a x (min d N) := by
  obtain ⟨W,w⟩ := h
  refine ⟨t^(d-min d N) • W,?_⟩
  rw [w,← MulAction.mul_smul,← pow_add,Nat.add_sub_of_le (min_le_left d N)]

theorem lift_of_ambient (e : factors N A E)
    (h : AmbientDepth (cut N (X:k⟦X⟧)) (residue N A) (reduce N E) d) :
    Through N (N+d) A := by
  have hmin := limit_depth h N
  apply (through_iff _).mpr
  intro i
  have hi := (lift_iff_depth (e i) (min_le_right d N)).mpr (pairs_of_ambient hmin i)
  rcases le_total d N with hd|hd
  · rwa [min_eq_left hd] at hi
  rw [min_eq_right hd] at hi
  exact arc_lift ((arc_iff (by omega)).mpr hi)

theorem complex_detector (e : factors N A E) (d : ℕ) :
    (Through N (N+d) A ↔ InDepth (cut N (X:k⟦X⟧)) (residue N A) (reduce N E) d) ∧
    (Through N (N+d) A ↔ AmbientDepth (cut N (X:k⟦X⟧)) (residue N A) (reduce N E) d) := by
  have mono : InDepth (cut N (X:k⟦X⟧)) (residue N A) (reduce N E) d →
      AmbientDepth (cut N (X:k⟦X⟧)) (residue N A) (reduce N E) d :=
    fun ⟨W,h⟩ => ⟨W,h⟩
  exact ⟨⟨inDepth_of_lift e,fun h => lift_of_ambient e (mono h)⟩,
    ⟨fun h => mono (inDepth_of_lift e h),lift_of_ambient e⟩⟩

theorem formal_detector (e : factors N A E) :
    Formal N A ↔ project (residue N A) (reduce N E) = 0 := by
  rw [horizon (M:=N+N) _ (by omega),(complex_detector e N).2]
  have kill : (cut N (X:k⟦X⟧))^N = 0 := by
    rw [←map_pow]; exact (null_iff _).mpr (dvd_refl _)
  unfold AmbientDepth
  rw [kill]
  have z (W : coker (residue N A)) : (0 : ModT k N) • W = 0 := by
    obtain ⟨C,rfl⟩ := (LinearMap.range (cob (residue N A))).mkQ_surjective W
    rw [←map_smul]
    have hz : (0 : ModT k N) • C = 0 := funext fun i => kill_mat (C i)
    rw [hz,map_zero]
  exact ⟨fun ⟨W,h⟩ => h.trans (z W),fun h => ⟨0,h.trans (z 0).symm⟩⟩
end
end ManyStep
