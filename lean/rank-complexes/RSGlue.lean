import MSAssembly
import SYMinor
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace RankSeq
noncomputable section
variable {k : Type} [Field k] {m n N M : ℕ}
abbrev Space (v : ℕ → ℕ) (i : ℕ) := Fin (v i)
abbrev Maps (v : ℕ → ℕ) (k : Type) [Field k] := ManyStep.Seq (Space v) k⟦X⟧

/-- A shared replacement of A keeps both exterior factorizations through A
and every minor-ideal condition on a different representative B. -/
theorem trim (A B : Matrix (Fin m) (Fin n) k⟦X⟧) (near : red N B = red N A) :
    ∃ (P L : Matrix (Fin m) (Fin m) k⟦X⟧) (Q R : Matrix (Fin n) (Fin n) k⟦X⟧),
       P*A = A*Q ∧ P*A = L*B*R ∧ red N (P*A) = red N A := by
  obtain ⟨L,S,h,u⟩ := splice A B near
  obtain ⟨P,R,g,e⟩ := splice (L*B) A (u.trans near).symm
  exact ⟨P,L,S*R,R,by rw [g,h,Matrix.mul_assoc],g,e⟩

variable {v : ℕ → ℕ}
def Small (N : ℕ) (r : ℕ → ℕ) (A : Maps v k) (x : k⟦X⟧) :=
  ∀ i, ∃ B, Near N B (A i) ∧ Minors x (r i + 1) B

def Together (N : ℕ) (r : ℕ → ℕ) (A : Maps v k) (x : k⟦X⟧) :=
  ∃ D : Maps v k, (∀ i, Near N (D i) (A i)) ∧ (∀ i, Minors x (r i + 1) (D i)) ∧
    ∀ i j l, x ∣ (D i * D (i+1)) j l

def Products (N : ℕ) (A : Maps v k) (x : k⟦X⟧) :=
  ∃ D : Maps v k, (∀ i, Near N (D i) (A i)) ∧ ∀ i j l, x ∣ (D i * D (i+1)) j l

theorem product_stable {p q : ℕ} {B : Matrix (Fin p) (Fin q) k⟦X⟧}
    {x : k⟦X⟧} (h : ∀ i j, x ∣ B i j) (P : Matrix (Fin p) (Fin p) k⟦X⟧)
    (Q : Matrix (Fin q) (Fin q) k⟦X⟧) :
    ∀ i j, x ∣ (P * B * Q) i j := by
  intro i j
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum (fun a _ => dvd_mul_of_dvd_left ?_ _)
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun b _ => dvd_mul_of_dvd_right (h _ _) _

theorem split (r : ℕ → ℕ) (A : Maps v k) (x : k⟦X⟧) :
    Together N r A x ↔ Products N A x ∧ Small N r A x := by
  constructor
  · rintro ⟨D,d,g,e⟩
    exact ⟨⟨D,d,e⟩,fun i => ⟨_,d i,g i⟩⟩
  rintro ⟨⟨D,d,e⟩,small⟩
  choose B b g using small
  choose P L Q R h t u using fun i => trim (D i) (B i)
    (((near_iff _ _).mp (b i)).trans ((near_iff _ _).mp (d i)).symm)
  refine ⟨fun i => P i * D i,?_,?_,?_⟩
  · exact fun i => (near_iff _ _).mpr ((u i).trans ((near_iff _ _).mp (d i)))
  · intro i
    change Minors x _ (P i * D i)
    rw [t i]
    exact ((g i).left _).right _
  · intro i
    change ∀ j l, x ∣ ((P i * D i) * (P (i+1) * D (i+1))) j l
    rw [h (i+1),←Matrix.mul_assoc,Matrix.mul_assoc (P i)]
    exact product_stable (e i) _ _

theorem finite_test (r : ℕ → ℕ) (A : Maps v k) :
    Together N r A (X^M) ↔ (∀ i, Lift N M (A i) (A (i+1))) ∧ Small N r A (X^M) := by
  rw [split,← through_iff A]
  rfl

theorem arc_test (r : ℕ → ℕ) (A : Maps v k) :
    Together N r A 0 ↔ (∀ i, Arc N (A i) (A (i+1))) ∧ Small N r A 0 := by
  rw [split,← formal_iff A]
  have f : Products N A 0 ↔ Formal N A := by
    constructor
    · rintro ⟨D,d,e⟩
      exact ⟨D,d,fun i => Matrix.ext (fun j l => zero_dvd_iff.mp (e i j l))⟩
    rintro ⟨D,d,e⟩
    exact ⟨D,d,fun i j l => by rw [e]; exact dvd_zero _⟩
  exact and_congr_left' f

theorem local_test (r : ℕ → ℕ) (A : Maps v k) (x : k⟦X⟧) :
    Together N r A x ↔ ∀ i, ∃ L R, Near N L (A i) ∧ Near N R (A (i+1)) ∧
      Minors x (r i + 1) L ∧ Minors x (r (i+1) + 1) R ∧ ∀ j l, x ∣ (L*R) j l := by
  constructor
  · rintro ⟨D,d,g,h⟩ i
    exact ⟨_,_,d i,d (i+1),g i,g (i+1),h i⟩
  intro h
  choose L R a b u _ g using h
  apply (split r A x).mpr
  refine ⟨?_,fun i => ⟨_,a i,u i⟩⟩
  exact assemble A (fun _ C => ∀ j l, x ∣ C j l)
    (fun _ _ P Q e => product_stable e P Q)
    (fun i => ⟨_,_,a i,b i,g i⟩)
end
end RankSeq
