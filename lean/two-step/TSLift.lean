import TSClass
open PowerSeries Matrix SmithJet
namespace TwoStep
noncomputable section
variable {k : Type} [Field k] {m n l : Type} [Fintype n] {N M d : ℕ}
variable {A : Matrix m n k⟦X⟧} {B : Matrix n l k⟦X⟧} {E : Matrix m l k⟦X⟧}

theorem arc_lift (h : Arc N A B) : Lift N M A B := by
  obtain ⟨C,D,a,b,e⟩ := h
  exact ⟨C,D,a,b,by rw [e]; intro i j; simp⟩

theorem arc_iff [Fintype m] (big : 2*N-1 ≤ M) : Arc N A B ↔ Lift N M A B := by
  refine ⟨arc_lift,?_⟩
  rintro ⟨C,D,a,b,h⟩
  obtain ⟨F,G,f,g,e,_⟩ := repairAux Finset.univ C D (by simp)
    (N:=N) (fun i j => (pow_dvd_pow _ big).trans (h i j))
  exact ⟨F,G,(near_iff _ _).mpr (((near_iff _ _).mp f).trans ((near_iff _ _).mp a)),
    (near_iff _ _).mpr (((near_iff _ _).mp g).trans ((near_iff _ _).mp b)),e⟩

theorem shift (e : A*B = (X:k⟦X⟧)^N • E) (U : Matrix n l k⟦X⟧) (V : Matrix m n k⟦X⟧) :
    (A - (X:k⟦X⟧)^N • V) * (B - (X:k⟦X⟧)^N • U) =
      (X:k⟦X⟧)^N • (E - (A*U + V*B) + (X:k⟦X⟧)^N • (V*U)) := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,e,
    smul_add,smul_sub]
  abel

theorem kill_mat (C : Matrix m l (ModT k N)) : (0 : ModT k N) • C = 0 := by
  apply Matrix.ext
  intro i j
  exact zero_mul _

theorem near_sub (C : Matrix m l k⟦X⟧) (U : Matrix m l k⟦X⟧) :
    Near N (C - (X:k⟦X⟧)^N • U) C := by
  rw [near_iff,red_sub,red_smul,(null_iff _).mpr (dvd_refl _),kill_mat,sub_zero]

theorem as_sub {C D : Matrix m l k⟦X⟧} (h : Near N D C) :
    ∃ U, D = C - (X:k⟦X⟧)^N • U := by
  obtain ⟨U,e⟩ := (factor (N:=N) (C-D)).mp (fun i j => by
    change _ ∣ C i j - D i j
    rw [← neg_sub]; exact dvd_neg.mpr (h i j))
  exact ⟨U,by rw [← e,sub_sub_cancel]⟩

theorem lift_iff_depth (e : A*B = (X:k⟦X⟧)^N • E) (le : d ≤ N) :
    Lift N (N+d) A B ↔ Depth (cut N X) (red N A) (red N B) (red N E) d := by
  have kill : cut N ((X:k⟦X⟧)^N) = 0 := (null_iff _).mpr (dvd_refl _)
  rw [depth_iff]
  constructor
  · rintro ⟨C,D,a,b,h⟩
    obtain ⟨V,rfl⟩ := as_sub a
    obtain ⟨U,rfl⟩ := as_sub b
    obtain ⟨W,w⟩ := (factor _).mp h
    rw [shift e,pow_add,MulAction.mul_smul] at w
    have hw := congrArg (red N) (cancel w)
    rw [red_add,red_sub,red_smul,kill,kill_mat,add_zero,red_smul,map_pow,
      red_add,red_mul,red_mul] at hw
    exact ⟨red N U,red N V,red N W,by rw [add_comm];exact sub_eq_iff_eq_add.mp hw⟩
  · rintro ⟨u,v,w,h⟩
    obtain ⟨U,rfl⟩ := red_surj u
    obtain ⟨V,rfl⟩ := red_surj v
    obtain ⟨W,rfl⟩ := red_surj w
    refine ⟨_,_,near_sub A V,near_sub B U,?_⟩
    have diff : High N (E - (A*U + V*B) + (X:k⟦X⟧)^N • (V*U) - (X:k⟦X⟧)^d • W) := by
      rw [high_iff,red_sub,red_add,red_sub,red_add,red_mul,red_mul,red_smul,kill,
        kill_mat,add_zero,red_smul,map_pow,h]
      abel
    rw [shift e]
    intro i j
    rw [pow_add, Matrix.smul_apply,smul_eq_mul]
    apply mul_dvd_mul_left
    have h₁ := (pow_dvd_pow _ le).trans (diff i j)
    exact (dvd_sub_left (show (X:k⟦X⟧)^d ∣ ((X:k⟦X⟧)^d • W) i j from ⟨W i j,rfl⟩)).mp h₁

theorem arc_iff_zero [Fintype m] (e : A*B = (X:k⟦X⟧)^N • E) :
    Arc N A B ↔ (boundaries (red N A) (red N B)).mkQ (red N E) = 0 := by
  rw [arc_iff (M:=N+N) (by omega),lift_iff_depth e le_rfl]
  have kill : (cut N (X:k⟦X⟧))^N = 0 := by
    rw [←map_pow]; exact (null_iff _).mpr (dvd_refl _)
  unfold Depth
  rw [kill]
  have z (W : Ob (red N A) (red N B)) : (0 : ModT k N) • W = 0 := by
    obtain ⟨C,rfl⟩ := (boundaries (red N A) (red N B)).mkQ_surjective W
    rw [←map_smul,kill_mat,map_zero]
  exact ⟨fun ⟨W,h⟩ => h.trans (z W),fun h => ⟨0,h.trans (z 0).symm⟩⟩

theorem last_iff (e : A*B = (X:k⟦X⟧)^N • E) (lt : d < N) :
    (Lift N (N+d) A B ∧ ¬ Lift N (N+d+1) A B) ↔
      Depth (cut N X) (red N A) (red N B) (red N E) d ∧
      ¬ Depth (cut N X) (red N A) (red N B) (red N E) (d+1) := by
  rw [Nat.add_assoc N d 1,lift_iff_depth e lt.le,lift_iff_depth e lt]
end
end TwoStep
