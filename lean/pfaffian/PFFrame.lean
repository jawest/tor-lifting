import PFSpan
import PFCycles
import PFLift

namespace SmithJet.Pf
open CategoryTheory PowerSeries Finset
noncomputable section
variable {B : Type} [CommRing B] {N n r : ℕ} {a : ℕ → ℕ} {t : B}
variable {S : ShortComplex (ModuleCat.{0} B)}

/-- Coordinates after the same change of basis acts contragrediently on
the two middle spaces. Only the upper triangle enters the Pfaffians. -/
structure Frame (S : ShortComplex (ModuleCat.{0} B)) (t : B) (N n r : ℕ) (a : ℕ → ℕ) where
  size : 2*(r+1)≤n
  pad : ∀ i, n/2 ≤ i → a i=N
  coord : S.X₂ ≃ₗ[B] (Fin n → B)
  dual : S.X₃ ≃ₗ[B] (Fin n → B)
  congr : ∀ v i, dual (S.g v) i = ∑ j : Fin n,form t a i.val j.val * coord v j
  span : ∀ v, (∃ w, S.f w=v) ↔ coord v ∈ cof n r (form t a)

theorem back (t : B) (a : ℕ → ℕ) (i : ℕ) : form t a (2*i+1) (2*i)= -t^a i := by
  rw [form,if_neg,if_pos]
  · rw [show 2*i/2=i by omega]
  all_goals simp only [packed,pair,Prod.mk.injEq]; omega

theorem unique_mate (i j k : ℕ) (diff : j≠k)
    (pairing : packed (i,k) ∨ packed (k,i)) : form t a i j=0 := by
  rw [form,if_neg,if_neg] <;>
    simp only [packed,pair,Prod.mk.injEq] at * <;> omega

theorem Frame.cycles (d : Frame S t N n r a) (nil : t^N=0) (v : S.X₂) :
    S.g v=0 ↔ ∀ i,t^a (i.val/2)*d.coord v i=0 := by
  rw [←d.dual.map_eq_zero_iff,funext_iff]
  simp only [d.congr,Pi.zero_apply]
  constructor
  · intro zero j
    by_cases large : n/2 ≤ j.val/2
    · rw [d.pad _ large,nil,zero_mul]
    let b := j.val/2
    by_cases left : j.val=2*b
    · let i : Fin n := ⟨2*b+1,by unfold b;omega⟩
      have h := zero i
      rw [sum_eq_single_of_mem j (mem_univ _)] at h
      · rw [left,show i.val=2*b+1 from rfl,back,neg_mul,neg_eq_zero] at h
        exact h
      intro k _ diff
      rw [unique_mate _ _ j.val (Fin.val_ne_of_ne diff),zero_mul]
      right; simp only [packed,pair,i,Prod.mk.injEq]; omega
    let i : Fin n := ⟨2*b,by unfold b;omega⟩
    have right : j.val=2*b+1 := by unfold b at *;omega
    have h := zero i
    rw [sum_eq_single_of_mem j (mem_univ _)] at h
    · rw [right,show i.val=2*b from rfl,on_pair] at h
      exact h
    intro k _ diff
    rw [unique_mate _ _ j.val (Fin.val_ne_of_ne diff),zero_mul]
    left; simp only [packed,pair,i,Prod.mk.injEq]; omega
  intro zero i
  apply sum_eq_zero
  intro j _
  rw [form]
  split
  · rename_i p
    have eq : i.val/2=j.val/2 := by simp only [packed,pair,Prod.mk.injEq] at p;omega
    rw [eq,zero]
  split
  · rw [neg_mul,zero,neg_zero]
  rw [zero_mul]

def Frame.pairs (d : Frame S t N n r a) (c : ChainRing t N) (h : Valid N r a) :
    Paired S t N r n a where
  coord := d.coord
  cycles := d.cycles c.nil
  bounds := fun v => (d.span v).trans (cofactor_iff h.asc d.size c.nil _)

/-- Use one length per pair for the last-modulus formula. -/
def horizon (N r : ℕ) (f : ℕ → ℕ) :=
  max (pref (fun i => f (2*i)) (r+1)) (N+f (2*r))

theorem horizon_eq (N r : ℕ) (a : ℕ → ℕ) : horizon N r (listLen N r a)=bound N r a := by
  have eq : (fun i => listLen N r a (2*i))=len N r a := funext fun i => (paired N r a i).1
  rw [horizon,eq,(paired N r a r).1];rfl

theorem odd (k : Type) [Field k] {m : ℕ} (hm : r<m) (h : Valid N r a) (pad : a m=N) :
    let f := listLen N r a
    (Arc k N (2*m+1) r a ↔ f (2*r)=f (2*m)) ∧
    (∀ p,Lifts k N (2*m+1) r a p ↔ f (2*r)=f (2*m) ∨ p≤horizon N r f) := by
  dsimp only
  rw [(paired N r a r).1,odd_readout h hm pad,horizon_eq]
  exact ⟨arc_test k (by omega) h,finite_test k (by omega) h⟩
end
end SmithJet.Pf
