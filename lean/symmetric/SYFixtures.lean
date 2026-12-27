import SYDerived
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace SmithJet.Sym.Fixture
open Matrix PowerSeries
noncomputable section
variable (k : Type) [Field k]

def u (i : ℕ) := if i=0 then 1 else 3
def v (i : ℕ) := if i<2 then 2 else 3

theorem hu : Valid 3 1 u := by
  constructor
  · intro i j h; unfold u; split_ifs <;> omega
  · intro i;unfold u;split <;> omega
  decide

theorem hv : Valid 3 1 v := by
  constructor
  · intro i j h; unfold v; split_ifs <;> omega
  · intro i;unfold v;split <;> omega
  decide

def t : ModT k 3 := cut 3 X
def A : Mat 2 2 (ModT k 3) := !![t k, 0; 0, 0]
def H : Mat 2 2 (ModT k 3) := !![0, (t k)^2; (t k)^2, 0]
def swap : Mat 2 2 k⟦X⟧ := !![0,1;1,0]
def wideA : Mat 3 3 (ModT k 3) := !![t k, 0, 0; 0, 0, 0; 0, 0, 0]
def wideH : Mat 3 3 (ModT k 3) := !![0, (t k)^2, 0; (t k)^2, 0, 0; 0, 0, 0]
def exchange : Mat 3 3 k⟦X⟧ := !![0,1,0;1,0,0;0,0,1]

theorem invol : swap k * swap k=1 := by
  apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> simp [swap,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem invol3 : exchange k * exchange k=1 := by
  apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> simp [exchange,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]

def normalA : Normal u (A k) where
  U := 1
  L := 1
  V := 1
  R := 1
  ul := one_mul _
  vr := one_mul _
  rv := one_mul _
  eqn := by
    rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul,Matrix.mul_one]
    apply Matrix.ext;intro i j
    have nil := (truncation k 3).nil
    fin_cases i <;> fin_cases j <;> simp [A,t,smith,u,nil]

def normalH : Normal v (H k) where
  U := 1
  L := 1
  V := swap k
  R := swap k
  ul := one_mul _
  vr := invol k
  rv := invol k
  eqn := by
    rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul]
    apply Matrix.ext;intro i j
    fin_cases i <;> fin_cases j <;> simp [H,t,smith,v,swap,Matrix.mul_apply,Fin.sum_univ_two]

def normalWideA : Normal u (wideA k) where
  U := 1
  L := 1
  V := 1
  R := 1
  ul := one_mul _
  vr := one_mul _
  rv := one_mul _
  eqn := by
    rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul,Matrix.mul_one]
    apply Matrix.ext;intro i j
    have nil := (truncation k 3).nil
    fin_cases i <;> fin_cases j <;> simp [wideA,t,smith,u,nil]

def normalWideH : Normal v (wideH k) where
  U := 1
  L := 1
  V := exchange k
  R := exchange k
  ul := one_mul _
  vr := invol3 k
  rv := invol3 k
  eqn := by
    rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul]
    apply Matrix.ext;intro i j
    have nil := (truncation k 3).nil
    fin_cases i <;> fin_cases j <;>
      simp [wideH,t,smith,v,nil,exchange,Matrix.mul_apply,Fin.sum_univ_three]

theorem symA : (A k)ᵀ=A k := by
  apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> rfl

theorem symH : (H k)ᵀ=H k := by
  apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> rfl

theorem outcomes : SymArc (A k) 1 ∧ ¬SymArc (H k) 1 ∧
    SymLift (H k) 1 4 ∧ ¬SymLift (H k) 1 5 := by
  obtain ⟨ga,_,_⟩ := sym_readings (normalA k) hu (by decide) (symA k)
  obtain ⟨gb,fb,_⟩ := sym_readings (normalH k) hv (by decide) (symH k)
  rw [ga,gb,fb 4,fb 5];unfold Pass;decide

theorem binary : SymArc (A (ZMod 2)) 1 ∧ ¬SymArc (H (ZMod 2)) 1 ∧
    SymLift (H (ZMod 2)) 1 4 ∧ ¬SymLift (H (ZMod 2)) 1 5 := outcomes _

theorem lengths :
    (∀ i : Fin 2,len 3 1 u i.val=1 ∧ len 3 1 v i.val=1) ∧
    len 2 1 (chop 2 u) 1=1 ∧ len 2 1 (chop 2 v) 1=2 ∧
    len 3 1 u 2=1 ∧ len 3 1 v 2=2 := by decide

theorem wide : SymArc (wideA k) 1 ∧ ¬SymArc (wideH k) 1 ∧
    SymLift (wideH k) 1 4 ∧ ¬SymLift (wideH k) 1 5 := by
  have sa : (wideA k)ᵀ=wideA k := by
    apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> rfl
  have sh : (wideH k)ᵀ=wideH k := by
    apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨ga,_,_⟩ := sym_readings (normalWideA k) hu (by decide) sa
  obtain ⟨gb,fb,_⟩ := sym_readings (normalWideH k) hv (by decide) sh
  rw [ga,gb,fb 4,fb 5];unfold Pass;decide

def same : Blocks (t k) 2 (len 3 1 u) ≃ₗ[ModT k 3] Blocks (t k) 2 (len 3 1 v) :=
  LinearEquiv.piCongrRight fun i => by rw [(lengths.1 i).1,(lengths.1 i).2]

theorem extra :
    ¬Nonempty (Blocks (t k) 3 (len 3 1 u) ≃ₗ[ModT k 3] Blocks (t k) 3 (len 3 1 v)) := by
  rintro ⟨e⟩
  have all : ∀ j : Fin 3, len 3 1 u j.val≤1 := by decide
  have c : ChainRing (t k) 3 := truncation k 3
  have left (w : Blocks (t k) 3 (len 3 1 u)) : (t k)^1 • w=0 := by
    funext i
    exact (ann c ((all i).trans (by decide : 1≤3)) 1).mpr (all i) (w i)
  have right (w : Blocks (t k) 3 (len 3 1 v)) : (t k)^1 • w=0 := by
    obtain ⟨w,rfl⟩ := e.surjective w
    rw [←map_smul,left,map_zero]
  have absurd : len 3 1 v (2:Fin 3).val≤1 := by
    apply (ann c (by decide : len 3 1 v (2:Fin 3).val≤3) 1).mp
    intro y
    have h := congrFun (right (Pi.single 2 y)) 2
    rwa [Pi.smul_apply,Pi.single_eq_same,Pi.zero_apply] at h
  exact (by decide : ¬len 3 1 v (2:Fin 3).val≤1) absurd
end
end SmithJet.Sym.Fixture
