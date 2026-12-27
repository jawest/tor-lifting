import NDRegression
namespace OddDerived
open DFour DFour.Odd DFour.Odd.Vis
noncomputable section
variable {B : Type} [CommRing B] {x y z u : B}

theorem ordinary (v : H x z (y^2-z*u^2)) (w : mh x y z u) :
    gh x y z u (fh x y z u v)=y • v ∧ th x y z u (th x y z u w)=z • w ∧
    gh x y z u (th x y z u (fh x y z u v))=(-x) • v := by
  obtain ⟨v,rfl⟩ := (Bd x z (y^2-z*u^2)).mkQ_surjective v
  obtain ⟨w,rfl⟩ := (mbd x y z u).mkQ_surjective w
  obtain ⟨a,b,c⟩ := descent y z u v.val w.val
  have eq : rawG y u (rawT z (rawF y u v.val))=(-x) • v.val := by
    have e : d x z (y^2-z*u^2) v.val=0 := v.property
    rw [c]
    apply Prod.ext
    · have h : x*v.val.1+ -(y^2-z*u^2)*v.val.2=0 := congrArg Prod.fst e
      change 0*v.val.1+ -(y^2-z*u^2)*v.val.2= -x*v.val.1
      linear_combination h
    have h : -z*v.val.1+x*v.val.2=0 := congrArg Prod.snd e
    change -z*v.val.1+0*v.val.2= -x*v.val.2
    linear_combination h
  refine ⟨?_,?_,?_⟩
  · rw [←map_smul]
    exact congrArg (Bd x z (y^2-z*u^2)).mkQ
      (show gcy x y z u (fcy x y z u v)=y • v from Subtype.ext a)
  · rw [←map_smul]
    exact congrArg (mbd x y z u).mkQ
      (show tcy x y z u (tcy x y z u w)=z • w from Subtype.ext b)
  rw [←map_smul]
  exact congrArg (Bd x z (y^2-z*u^2)).mkQ
    (show gcy x y z u (tcy x y z u (fcy x y z u v))=(-x) • v from Subtype.ext eq)

theorem Matches.laws {D : Diagram B} (h : Matches D x y z u) (v : D.P) (w : D.M) :
    D.g (D.f v)=y • v ∧ D.t (D.t w)=z • w ∧ D.g (D.t (D.f v))=(-x) • v := by
  obtain ⟨a,b,f,g,t⟩ := h
  obtain ⟨v,rfl⟩ := a.surjective v
  obtain ⟨w,rfl⟩ := b.surjective w
  obtain ⟨e1,e2,e3⟩ := ordinary v w
  simp only [←f,←g,←t,e1,e2,e3,map_smul,and_self]

open PowerSeries DFour.Orders
theorem native_laws {k : Type} [Field k] {n m : ℕ} {x y z : k⟦X⟧}
    (ρ : Surf k m →+* ModT k n) (ev : Eval ρ x y z) :
    let D := evaluated ρ
    ∀ (v : D.P) (w : D.M), D.g (D.f v)=cut n y • v ∧ D.t (D.t w)=cut n z • w ∧
      D.g (D.t (D.f v))=(-cut n x) • v :=
  (comparison ρ ev).laws
end
end OddDerived
