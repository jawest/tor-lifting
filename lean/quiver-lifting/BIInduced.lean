import BIFlat
open PowerSeries Matrix TwoStep QuiverJet
namespace Selected
noncomputable section
variable {k V E : Type} [Field k] {s t : E → V} {w : Pattern (flat s t)}
variable {N M : ℕ} {f g u v : E}

theorem place [DecidableEq E] (x : k⟦X⟧) (i : E) :
    let D := exampleAt f g u v x
    (i=f ∧ D i=O x) ∨ (i=g ∧ D i=G x) ∨ (i=u ∧ D i=B x) ∨
       (i=v ∧ D i=C k) ∨ D i=0 := by
  dsimp only [exampleAt]
  split_ifs <;> simp_all

theorem example_high [DecidableEq E] (loopless : ∀ i, s i ≠ t i) (r : Missing w f g u v)
    (a : ℕ) (k : Type) [Field k] :
    Relations w (exampleAt f g u v ((X:k⟦X⟧)^a)) (X^(3*a)) := by
  obtain ⟨_,_,_,_,_,_,oo,ii⟩ := disjoint loopless r
  obtain ⟨fu,fv,gu,uf,ug,vf,vg⟩ := local_products a k
  rw [flat_rel]
  intro i j e y z
  rcases place (f:=f) (g:=g) (u:=u) (v:=v) ((X:k⟦X⟧)^a) i with
    ⟨ei,b⟩|⟨ei,b⟩|⟨ei,b⟩|⟨ei,b⟩|b <;> rw [b]
  all_goals
    first
    | simp only [Matrix.zero_mul,Matrix.zero_apply,dvd_zero]
    | skip
  all_goals
    rcases place (f:=f) (g:=g) (u:=u) (v:=v) ((X:k⟦X⟧)^a) j with
      ⟨ej,d⟩|⟨ej,d⟩|⟨ej,d⟩|⟨ej,d⟩|d <;> rw [d]
  all_goals
    try subst i
    try subst j
    first
    | exact fu y z
    | exact (r.gv e).elim
    | solve | apply (oo _ _ _ _ e).elim <;> first | exact Or.inl rfl | exact Or.inr rfl
    | solve | apply (ii _ _ _ _ e).elim <;> first | exact Or.inl rfl | exact Or.inr rfl
    | simp [fv,gu,uf,ug,vf,vg]

def topRow (D : Square k) : Line k := D.submatrix (fun _ => 0) id
def lastCol (D : Square k) : Vec k := D.submatrix id (fun _ => 1)

theorem example_low [DecidableEq E] (loopless : ∀ i, s i ≠ t i) (r : Missing w f g u v)
    (a : ℕ) (D : E → Square k)
    (d : ∀ e, Near (a+1) (D e) (exampleAt f g u v (X^a) e))
    (p : Relations w D (X^M)) : M ≤ 3*a := by
  let A := exampleAt f g u v ((X:k⟦X⟧)^a)
  obtain ⟨fg,uv,fu,fv,gu,gv,_,_⟩ := disjoint loopless r
  have f0 : topRow (A f) 0 0 = X^a := by simp [A,exampleAt,topRow,O]
  have u1 : lastCol (A u) 1 0 = X^a := by simp [A,exampleAt,lastCol,B,Ne.symm fu,Ne.symm gu]
  have z : (topRow (A g)*lastCol (A v)) 0 0 = -X^a := by
    simp [topRow,lastCol,A,exampleAt,Ne.symm fg,Ne.symm fv,Ne.symm gv,Ne.symm uv,
      G,C,Matrix.mul_apply,Fin.sum_univ_two]
  have h := (flat_rel w D _).mp p
  rw [show 3*a = a+a+a by omega]
  apply obstruction (N:=a+1) (by omega) (by omega) (by omega) f0 u1 z
  exact ⟨topRow (D f),topRow (D g),lastCol (D u),lastCol (D v),
    fun _ j => d f 0 j,fun _ j => d g 0 j,fun i _ => d u i 1,fun i _ => d v i 1,
    fun _ _ => h f u r.fu 0 1,fun _ _ => h g u r.gu 0 1,fun _ _ => h f v r.fv 0 1⟩
end
end Selected
