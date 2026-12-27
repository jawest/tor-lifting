import QRSolve
import RSExtreme
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable {k : Type} [Field k]

abbrev bouquet (n t : ℕ) : Shape Unit (Fin t) := ⟨fun _ => (),fun _ => (),fun _ => n⟩

theorem bouquet_paths {n t : ℕ} (A : Rep (bouquet n t) k) :
    Paths (bouquet n t) A 0 ↔ ∀ i j, A i * A j = 0 := by
  constructor
  · intro h i j
    exact Matrix.ext fun a b => zero_dvd_iff.mp (h ()
      (row _ (e:=i) rfl a) (col _ (f:=j) rfl b))
  rintro h _ ⟨⟨i,_⟩,a⟩ ⟨⟨j,_⟩,b⟩
  exact zero_dvd_iff.mpr (congrArg (fun D => D a b) (h i j))

def signedLoop (a : k⟦X⟧) : Mat 2 2 k⟦X⟧ := !![a,-a; a,-a]

theorem loop_zero (a b : k⟦X⟧) : signedLoop a * signedLoop b = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signedLoop,Matrix.mul_apply,Fin.sum_univ_two]

theorem loop_rank (a : k⟦X⟧) (ne : a ≠ 0) : RankSeq.ExactRank 1 (signedLoop a) := by
  constructor
  · by_contra bad
    have := RankSeq.capacity _ _ (loop_zero a a) bad bad
    omega
  intro low
  have := zero_dvd_iff.mp (low (fun _ => 0) (fun _ => 0))
  simp [det_fin_one,signedLoop,ne] at this

def twoLoops (k : Type) [Field k] : Rep (bouquet 2 2) k :=
  fun i => signedLoop (if i=0 then X else 0)

theorem signed_success (k : Type) [Field k] :
    Prescribed 2 (fun _ => 1) (twoLoops k) := by
  let F : Rep (bouquet 2 2) k := fun i => signedLoop (if i=0 then X else X^2)
  refine ⟨F,?_,?_,(bouquet_paths F).mpr (fun _ _ => loop_zero _ _)⟩
  · intro i
    change Near 2 (signedLoop (k:=k) (if i=0 then X else X^2))
      (signedLoop (if i=0 then X else 0))
    intro j l;fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [signedLoop]
  intro i
  apply loop_rank
  split <;> simp

def crowded (k : Type) [Field k] : Rep (bouquet 4 4) k :=
  fun e => Matrix.of fun i j => if e ≠ 3 ∧ i=e ∧ j=3 then X else 0

def want (i : Fin 4) := if i=3 then 2 else 1

theorem bounded (k : Type) [Field k] : Together (bouquet 4 4) 2 want (crowded k) 0 := by
  refine ⟨crowded k,fun _ => (near_iff _ _).mpr rfl,?_,(bouquet_paths _).mpr ?_⟩
  · intro e
    apply from_inj
    intro I J _ inj
    have big : 1 ≤ want e := by unfold want;split <;> omega
    have out : ∃ j, J j ≠ 3 := by
      by_contra! h
      have bad : (0 : Fin (want e+1)) = ⟨1,by omega⟩ :=
        inj ((h _).trans (h _).symm)
      exact Nat.zero_ne_one (congrArg Fin.val bad)
    obtain ⟨j,d⟩ := out
    exact zero_dvd_iff.mpr (det_eq_zero_of_column_eq_zero j (by intro i; simp [crowded,d]))
  intro e f
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : l=3
  · subst l; by_cases a : f=3
    · simp [crowded,a]
    simp [crowded,a,Ne.symm a]
  simp [crowded,h]

theorem crowded_failure (k : Type) [Field k] : ¬ Prescribed 2 want (crowded k) := by
  rintro ⟨D,d,r,h⟩
  let s : Fin 3 → Fin 4 := Fin.castSucc
  let B : Mat 4 3 k⟦X⟧ := Matrix.of (fun i j => D (s j) i 3)
  let C : Mat 4 3 k⟦X⟧ := Matrix.of fun i j => if i=s j then 1 else 0
  have first : C.submatrix s id = 1 := by
    ext i j; simp [C,s,Matrix.one_apply]
  have eq : D 3 * B = 0 :=
    Matrix.ext fun i j => congrArg (fun M => M i 3) ((bouquet_paths D).mp h 3 (s j))
  have near : Near 2 B ((X:k⟦X⟧)^1 • C) := by
    intro i j
    have ne : s j ≠ 3 := by fin_cases j <;> decide
    simpa [B,C,crowded,ne ,mul_ite] using d (s j) i 3
  have non : ¬Minors 0 3 B := by
    intro low
    have bad := (RankSeq.barrier (M:=4) (a:=1) C s id first B near).mp
      (dvd_trans (dvd_zero _) (low s id))
    omega
  have cap : 2+3 ≤ 4 := RankSeq.capacity _ _ eq (r 3).2 non
  omega
end
end QuiverJet
