import SLGraph
import SLDet
open PowerSeries
namespace Slope
noncomputable section
variable {k I : Type} [Field k] {N M : ℕ} {R : I → I → Prop}
variable {A : I → Point k} {p : I → Data k}
def Pres (N : ℕ) (A : I → Point k) (p : I → Data k) := ∀ i, Close N (A i) (p i).pt
def Lift (N : ℕ) (R : I → I → Prop) (A : I → Point k) (x : k⟦X⟧) :=
  ∃ D : I → Point k, (∀ i, Close N (D i) (A i)) ∧ ∀ i j, R i j → x ∣ wedge (D i) (D j)

def weight (p : I → Data k) (i : I) := (p i).a
def code (p : I → Data k) (i : I) := (p i).dig

theorem cover (N : ℕ) (A : I → Point k) : ∃ p, Pres N A p ∧ ∀ i, (p i).a ≤ N := by
  choose p le ne using fun i => present N (A i)
  exact ⟨p,ne,le⟩

theorem required (repr : Pres N A p) (lift : Lift N R A (X^M)) :
    Consistent N M R (weight p) (code p) := by
  obtain ⟨D,n,d⟩ := lift
  have norm (i : I) : ∃ q : Data k, q.a=(p i).a ∧ q.tag=(p i).tag ∧
      ((p i).a < N → q.pt=D i) ∧ X^(N-(p i).a) ∣ q.b-(p i).b := by
    by_cases h : (p i).a < N
    · obtain ⟨q,a,t,e,y⟩ := normalize h ((n i).trans (repr i))
      exact ⟨q,a,t,fun _ => e,y⟩
    exact ⟨p i,rfl,rfl,fun u => (h u).elim,by simp⟩
  choose q a t e y using norm
  apply consistency (f:=code q)
  constructor
  · intro i d lt
    exact Prod.ext (t i) (digits.mp (y i) d lt)
  rintro i j ⟨r,h,g⟩ s lt
  have z := d i j r
  rw [←e i h,←e j g,edge_iff] at z
  exact z s (by rw [a,a];exact lt)

theorem realize (repr : Pres N A p) {f : I → ℕ → Bool × k}
    (ok : Assignment N M R (weight p) (code p) f) : Lift N R A (X^M) := by
  let c (i : I) := PowerSeries.mk (fun d => (f i d).2)
  have val (i : I) : X^(N-(p i).a) ∣ c i - (p i).b := by
    rw [digits]
    intro d lt
    simp only [c,coeff_mk,ok.1 i d lt]
    rfl
  have build (i : I) (lt : (p i).a < N) :
      ∃ q : Data k, q.a=(p i).a ∧ q.tag=(p i).tag ∧ q.u=(p i).u ∧ q.b=c i := by
    have e : constantCoeff k (c i) = constantCoeff k (p i).b := by
      simpa only [coeff_zero_eq_constantCoeff_apply] using digits.mp (val i) 0 (by omega)
    exact ⟨⟨_,_,_,(p i).unit,c i,fun h => e.trans ((p i).inf h)⟩,rfl,rfl,rfl,rfl⟩
  choose q a t u b using build
  let D (i : I) : Point k := if h : (p i).a < N then (q i h).pt else (0,0)
  refine ⟨D,?_,?_⟩
  · intro i
    apply Close.trans _ (repr i).symm
    unfold D
    split
    · rename_i h
      rw [Data.pt,a,t,u,b]
      exact alter (p i) _ (val i)
    exact invisible _ (by omega)
  intro i j r
  by_cases h : (p i).a < N
  · by_cases g : (p j).a < N
    · rw [show D i=(q i h).pt from dif_pos h, show D j=(q j g).pt from dif_pos g,edge_iff]
      intro d lt
      rw [a,a] at lt
      have z := ok.2 i j ⟨r,h,g⟩
      have ti : (f i 0).1 = (p i).tag := congrArg Prod.fst (ok.1 i 0 (by unfold weight;omega))
      have tj : (f j 0).1 = (p j).tag := congrArg Prod.fst (ok.1 j 0 (by unfold weight;omega))
      have eq := z 0 (by unfold weight; omega)
      apply Prod.ext
      · simp only [Data.dig,t,←ti,←tj,eq]
      simp only [Data.dig,b,c,coeff_mk,z d lt]
    simp [D,g,wedge]
  simp [D,h,wedge]

theorem finite (repr : Pres N A p) :
    Lift N R A (X^M) ↔ Minimax N M R (weight p) (code p) := by
  rw [minimax_iff]
  refine ⟨required repr,fun h => ?_⟩
  obtain ⟨f,z⟩ := assign h
  exact realize repr z
end
end Slope
