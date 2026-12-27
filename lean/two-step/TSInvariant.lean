import TSLift
open PowerSeries Matrix SmithJet
namespace TwoStep
noncomputable section
variable {k : Type} [Field k] {m n l : Type} [Fintype n] {N M d : ℕ}
variable {A : Matrix m n k⟦X⟧} {B : Matrix n l k⟦X⟧} {E : Matrix m l k⟦X⟧}

/-- All finite precisions at and above the input length. -/
theorem detector [Fintype m] (e : A*B = (X:k⟦X⟧)^N • E) (d : ℕ) :
    Lift N (N+d) A B ↔ Depth (cut N X) (red N A) (red N B) (red N E) (min d N) := by
  rw [← lift_iff_depth e (min_le_right d N)]
  rcases le_total d N with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,←arc_iff (M:=N+d) (by omega),←arc_iff (M:=N+N) (by omega)]

section Maps
variable {m' n' l' : Type} [Fintype m] [Fintype m'] [Fintype n'] [Fintype l']
variable {A' : Matrix m' n' k⟦X⟧} {B' : Matrix n' l' k⟦X⟧} {E' : Matrix m' l' k⟦X⟧}
variable {R : Type} [CommRing R]

/-- A forward chain map and only the top two components of a backward map,
with the homotopy equation only in degree zero. -/
def Retracts [DecidableEq m] (a : Matrix m n R) (b : Matrix n l R)
    (a' : Matrix m' n' R) (b' : Matrix n' l' R) :=
  ∃ (F : Matrix m' m R) (G : Matrix n' n R) (H : Matrix l' l R)
    (P : Matrix m m' R) (Q : Matrix n n' R) (S : Matrix n m R),
    F*a = a'*G ∧ G*b = b'*H ∧ P*a' = a*Q ∧ P*F = 1 + a*S

theorem retract_depth [DecidableEq m] (t : R) (A : Matrix m n R) (B : Matrix n l R)
    (A' : Matrix m' n' R) (B' : Matrix n' l' R) (E : Matrix m l R) (E' : Matrix m' l' R)
    (F : Matrix m' m R) (G : Matrix n' n R) (H : Matrix l' l R)
    (P : Matrix m m' R) (Q : Matrix n n' R) (S : Matrix n m R)
    (b : G*B = B'*H) (c : P*A' = A*Q) (s : P*F = 1 + A*S)
    (eqn : (boundaries A' B).mkQ (F*E) = (boundaries A' B).mkQ (E'*H))
    (h : Depth t A' B' E' d) : Depth t A B E d := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ] at eqn
  obtain ⟨U,V,uv⟩ := eqn
  obtain ⟨L,J,W,w⟩ := (depth_iff _ _ _ _ _).mp h
  apply (depth_iff _ _ _ _ _).mpr
  refine ⟨Q * U + Q * (L * H) - S * E, P * V + P * (J * G), P * (W * H),?_⟩
  have key := congrArg (fun X => P * X) uv
  dsimp only at key
  rw [Matrix.mul_sub,←Matrix.mul_assoc,s,Matrix.add_mul,Matrix.one_mul,
      w,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_add] at key
  simp only [Matrix.mul_assoc, ← b] at key
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P (A'),c,← Matrix.mul_assoc P (A'),c] at key
  simp only [Matrix.mul_assoc] at key
  rw [←sub_eq_zero]
  convert sub_eq_zero.mpr key using 1
  abel

set_option maxHeartbeats 800000 in
theorem descends [DecidableEq m]
    (e : A*B = (X:k⟦X⟧)^N • E) (e' : A'*B' = (X:k⟦X⟧)^N • E')
    (ret : Retracts (red N A) (red N B) (red N A') (red N B'))
    (h : Depth (cut N X) (red N A') (red N B') (red N E') d) :
    Depth (cut N X) (red N A) (red N B) (red N E) d := by
  obtain ⟨F,G,H,P,Q,S,a,b,c,s⟩ := ret
  have eqn := naturality e e' F G H a b
  exact retract_depth _ _ _ _ _ _ _ F G H P Q S b c s eqn h

theorem lift_descends [DecidableEq m]
    (jet : High N (A*B)) (jet' : High N (A'*B'))
    (ret : Retracts (red N A) (red N B) (red N A') (red N B'))
    (h : Lift N (N+d) A' B') : Lift N (N+d) A B := by
  obtain ⟨E,e⟩ := (factor _).mp jet
  obtain ⟨E',e'⟩ := (factor _).mp jet'
  exact (detector e d).mpr (descends e e' ret ((detector e' d).mp h))

theorem arc_descends [DecidableEq m]
    (jet : High N (A*B)) (jet' : High N (A'*B'))
    (ret : Retracts (red N A) (red N B) (red N A') (red N B'))
    (h : Arc N A' B') : Arc N A B :=
  (arc_iff (M:=N+N) (by omega)).mpr (lift_descends jet jet' ret (arc_lift h))

end Maps
end
end TwoStep
