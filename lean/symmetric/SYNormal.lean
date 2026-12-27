import SYMinor
namespace SmithJet.Sym
open Matrix Finset PowerSeries
noncomputable section
variable {m n N r p : ℕ} {a : ℕ → ℕ} {k : Type} [Field k]
abbrev Mat (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R

/-- Ordinary two-sided Smith coordinates lifted to power series. No symmetry
or block-size assumptions on these changes of coordinates. -/
structure Normal (a : ℕ → ℕ) (A : Mat m n (ModT k N)) where
  U : Mat m m k⟦X⟧
  L : Mat m m k⟦X⟧
  V : Mat n n k⟦X⟧
  R : Mat n n k⟦X⟧
  ul : U*L=1
  vr : V*R=1
  rv : R*V=1
  eqn : L.map (cut N)*A*R.map (cut N)=(smith m n X a).map (cut N)

variable {A : Mat m n (ModT k N)} {M : Mat m n k⟦X⟧}

theorem Normal.near (s : Normal a A) (e : M.map (cut N)=A) :
    Near N a (s.L*M*s.R) := by
  have eq : (s.L*M*s.R).map (cut N)=(smith m n X a).map (cut N) := by
    rw [Matrix.map_mul,Matrix.map_mul,e,s.eqn]
  intro i j
  rw [←null_iff,map_sub,sub_eq_zero]
  exact congrArg (fun H : Mat m n (ModT k N) => H i j) eq

theorem perturb (h : Valid N r a) (near : Near N a M) :
    Minors (X^pref a (r+1)) (r+1) M := by
  apply from_inj
  intro I J _ hj
  have ⟨cnt,eq⟩ := indices (a:=a) J hj
  refine dvd_trans (pow_dvd_pow _ ((pref_min h.asc _ cnt).trans_eq eq))
    (factor_bound _ (fun j => a (J j).val) ?_)
  intro i j
  rw [submatrix_apply]
  have base : X^a (J j).val ∣ smith m n (X:k⟦X⟧) a (I i) (J j) := by
    simp only [smith,of_apply]
    split <;> simp
  simpa only [sub_add_cancel] using dvd_add (dvd_trans
    (pow_dvd_pow _ (h.cap _)) (near (I i) (J j))) base

theorem Normal.lower (s : Normal a A) (h : Valid N r a) (e : M.map (cut N)=A)
    (hp : p≤pref a (r+1)) : Minors (X^p) (r+1) M := by
  have d := ((perturb h (s.near e)).right s.V).left s.U
  rw [Matrix.mul_assoc (s.L*M),s.rv,Matrix.mul_one,←Matrix.mul_assoc,s.ul,Matrix.one_mul] at d
  exact fun I J => dvd_trans (pow_dvd_pow _ hp) (d I J)

theorem Normal.upper (s : Normal a A) (h : Valid N r a) (e : M.map (cut N)=A)
    (hm : r<m) (hn : r<n) (ar : a r<N)
    (v : Minors (X^p) (r+1) M) : p≤pref a (r+1) :=
  (first_minor hm hn h ar (s.near e)).mp (((v.left s.L).right s.R) _ _)

theorem any_lift (s : Normal a A) (h : Valid N r a) (e : M.map (cut N)=A)
    (hm : r<m) (hn : r<n) (ar : a r<N) :
    Minors (X^p) (r+1) M ↔ p≤pref a (r+1) :=
  ⟨s.upper h e hm hn ar,s.lower h e⟩


end
end SmithJet.Sym
