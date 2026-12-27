import BIShape
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym QuiverJet
namespace Selected
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N : ℕ} {q : Shape V E} (w : Pattern q)

def Roles (N : ℕ) (A : Rep q k) (x : k⟦X⟧) :=
  ∃ O I : Rep q k, (∀ e, Near N (O e) (A e)) ∧ (∀ e, Near N (I e) (A e)) ∧
    ∀ i j (r : w.rel i j) s t,
      x ∣ (O i * (I j).submatrix (Fin.cast (congrArg q.dim (w.atVertex r))) id) s t

/-- Role separation and independent minor constraints work for any selected
monomial relations. Each repeated occurrence in one role must use the same lift. -/
theorem roles (r : E → ℕ) (A : Rep q k) (x : k⟦X⟧) :
    Joint w N r A x ↔ Roles w N A x ∧ Small q N r A x := by
  constructor
  · rintro ⟨D,d,g,h⟩
    exact ⟨⟨D,D,d,d,h⟩,fun i => ⟨_,d i,g i⟩⟩
  rintro ⟨⟨O,I,o,i,h⟩,small⟩
  have link (e : E) :
      ∃ (P : Mat (q.dim (q.dst e)) (q.dim (q.dst e)) k⟦X⟧)
        (Q : Mat (q.dim (q.src e)) (q.dim (q.src e)) k⟦X⟧),
        Near N (P*O e) (A e) ∧ P*O e=I e*Q ∧ Minors x (r e+1) (P*O e) := by
    obtain ⟨B,b,g⟩ := small e
    obtain ⟨P,Q,t,d⟩ := splice (I e) (O e)
      (((near_iff _ _).mp (o e)).trans ((near_iff _ _).mp (i e)).symm)
    have l := d.trans ((near_iff _ _).mp (o e))
    obtain ⟨U,L,W,R,a,y,z⟩ := RankSeq.trim (P*O e) B (((near_iff _ _).mp b).trans l.symm)
    refine ⟨U*P,Q*W,?_,?_,?_⟩
    · rw [Matrix.mul_assoc];exact (near_iff _ _).mpr (z.trans l)
    · rw [Matrix.mul_assoc,a,t,Matrix.mul_assoc]
    rw [Matrix.mul_assoc,y]
    exact (g.left L).right R
  choose P Q d eq m using link
  refine ⟨fun e => P e * O e,d,m,?_⟩
  intro e f a s t
  let J := Fin.cast (congrArg q.dim (w.atVertex a))
  change x ∣ (P e * O e * (P f * O f).submatrix J id) s t
  rw [eq f]
  change x ∣ (P e * O e * ((I f).submatrix J id * Q f)) s t
  rw [←Matrix.mul_assoc,Matrix.mul_assoc (P e)]
  exact RankSeq.product_stable (h e f a) _ _ _ _
end
end Selected
