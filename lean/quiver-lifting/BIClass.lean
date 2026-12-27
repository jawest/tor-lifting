import BIInduced
open PowerSeries Matrix TwoStep QuiverJet
namespace Selected
noncomputable section
variable {V E : Type} {s t : E → V}

/-- Every induced missing corner on a loopless quiver yields a jet
in dimension two everywhere, with exact last length 3*(N-1). -/
theorem excess (w : Pattern (flat s t)) (k : Type) [Field k]
    (loopless : ∀ i, s i ≠ t i) (bad : ¬ Rect w) (a : ℕ) :
    ∃ A : E → Square k, Relations w A (X^(3*a)) ∧
      ∀ M, (∃ D : E → Square k, (∀ e, Near (a+1) (D e) (A e)) ∧
        Relations w D (X^M)) ↔ M ≤ 3*a := by
  classical
  obtain ⟨f,g,u,v,r⟩ := (not_rect w).mp bad
  have big := example_high loopless r a k
  refine ⟨_,big,?_⟩
  intro M
  constructor
  · rintro ⟨D,d,h⟩
    exact example_low loopless r a D d h
  intro small
  exact ⟨_,fun i => (near_iff _ _).mpr rfl,
    fun i j h l b => (pow_dvd_pow _ small).trans (big i j h l b)⟩

/-- For loopless patterns, the validity of the 2N-1 horizon in constant
dimension two already characterizes disjoint unions of bicliques. -/
theorem dichotomy [Fintype E] (w : Pattern (flat s t)) (k : Type) [Field k]
    (loopless : ∀ i, s i ≠ t i) (N : ℕ) (pos : 2 ≤ N) :
    (∀ A : E → Square k, Relations w A (X^(2*N-1)) →
      ∃ D : E → Square k, (∀ i, Near N (D i) (A i)) ∧ Relations w D 0) ↔ Rect w := by
  constructor
  · intro lift
    by_contra bad
    obtain ⟨A,hi,least⟩ := excess w k loopless bad (N-1)
    have le : 2*N-1 ≤ 3*(N-1) := by omega
    obtain ⟨D,d,r⟩ := lift A (fun i j h l b => (pow_dvd_pow _ le).trans (hi i j h l b))
    have fail := (least (3*(N-1)+1)).mp ⟨D,by rwa [show N-1+1=N by omega],
      fun i j h l b => dvd_trans (dvd_zero _) (r i j h l b)⟩
    omega
  intro good A h
  have loc := global_to_local (expand w) (N:=N) (A:=A)
    (fun _ => (near_iff _ _).mpr rfl) ((relations_iff w good A _).mp h)
  obtain ⟨D,d,p⟩ := local_to_global (expand w) A
    ((local_limit (expand w) A (le_refl (2*N-1))).mpr loc)
  exact ⟨D,d,(relations_iff w good D _).mpr p⟩

abbrev loop3 : Shape Unit Unit := ⟨fun _ => (),fun _ => (),fun _ => 3⟩
def single (P : Prop) : Pattern loop3 := ⟨fun _ _ => P,fun _ => rfl⟩

theorem selective_loop (P : Prop) (k : Type) [Field k] (M : ℕ) (le : 2 ≤ M) :
    (∀ A : Rep loop3 k, Joint (single P) 2 (fun _ => 2) A (X^M) →
      Joint (single P) 2 (fun _ => 2) A 0) ↔ (P → 3 ≤ M) ∧ (¬P → 4 ≤ M) := by
  have h : Rect (single P) := fun _ _ _ _ g _ _ => g
  refine (horizon _ h k (fun _ => 2) 1 M le).trans ?_
  by_cases p : P <;> simp [single,Active,Enabled,loop3,p] <;> omega
end
end Selected
