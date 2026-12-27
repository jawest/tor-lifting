import DRNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort
namespace SmithJet
open Finset Matrix
noncomputable section
variable {B : Type} [CommRing B] {N m n r : ℕ} {a : ℕ → ℕ} {t : B}

def smith (m n : ℕ) (t : B) (a : ℕ → ℕ) : Matrix (Fin m) (Fin n) B :=
  Matrix.of (fun i j => if i.val=j.val then t^a j.val else 0)

theorem factor_bound (A : Matrix (Fin r) (Fin r) B) (e : Fin r → ℕ)
    (div : ∀ i j, t^(e j) ∣ A i j) : t^(∑ j, e j) ∣ A.det := by
  choose M h using div
  have eq : A=Matrix.of (fun i j => t^(e j)*Matrix.of M i j) := Matrix.ext h
  rw [eq,Matrix.det_mul_row (fun i => t^(e i)) (Matrix.of M),prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

theorem indices (J : Fin r → Fin n) (hj : Function.Injective J) :
    (univ.image (fun i => (J i).val)).card=r ∧
    (∑ i ∈ univ.image (fun i => (J i).val), a i)=∑ i,a (J i).val := by
  have inj : Function.Injective (fun i => (J i).val) := Fin.val_injective.comp hj
  exact ⟨by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],sum_image inj.injOn⟩

theorem smith_bound (I : Fin r → Fin m) (J : Fin r → Fin n) :
    t^(∑ i,a (J i).val) ∣ ((smith m n t a).submatrix I J).det := by
  apply factor_bound _ (fun i => a (J i).val)
  intro i j
  simp only [smith,submatrix_apply,of_apply]
  split <;> simp

theorem minordiv (asc : Monotone a) (I : Fin r → Fin m) (J : Fin r → Fin n)
    (hj : Function.Injective J) :
    t^(pref a r) ∣ ((smith m n t a).submatrix I J).det := by
  have ⟨c,e⟩ := indices (a:=a) J hj
  exact dvd_trans (pow_dvd_pow _ ((pref_min asc _ c).trans_eq e)) (smith_bound I J)

theorem skipdiv (asc : Monotone a) (I : Fin r → Fin m) (J : Fin r → Fin n)
    (hj : Function.Injective J) (j : Fin n) (out : ∀ i,J i≠j) :
    t^(beta N r a j.val) ∣ ((smith m n t a).submatrix I J).det := by
  have ⟨c,e⟩ := indices (a:=a) J hj
  have h : j.val ∉ univ.image (fun i => (J i).val) := by
    intro mem
    obtain ⟨i,_,hi⟩ := mem_image.mp mem
    exact out i (Fin.ext hi)
  exact dvd_trans (pow_dvd_pow _ ((min_le_right _ _).trans
    ((skip_min asc _ c h).trans_eq e))) (smith_bound I J)

theorem aligned (I : Fin r → Fin m) (J : Fin r → Fin n)
    (hj : Function.Injective J) (eq : ∀ i,(I i).val=(J i).val) :
    ((smith m n t a).submatrix I J).det=t^(∑ i,a (J i).val) := by
  have h : (smith m n t a).submatrix I J=Matrix.diagonal (fun i => t^(a (J i).val)) := by
    ext i j
    simp only [smith,submatrix_apply,of_apply,eq,diagonal_apply,Fin.val_inj,hj.eq_iff]
    split <;> simp_all
  rw [h,det_diagonal,prod_pow_eq_pow_sum]

def start (h : r≤m) : Fin r → Fin m := fun i => ⟨i.val,lt_of_lt_of_le i.isLt h⟩
theorem start_inj (h : r≤m) : Function.Injective (start h) :=
  fun _ _ e => Fin.ext (congrArg (@Fin.val m) e)

theorem start_sum (a : ℕ → ℕ) (r : ℕ) : (∑ i : Fin r, a i.val)=pref a r := by
  have eq : univ.image (@Fin.val r) = range r := by
    ext i; simp only [mem_image,mem_univ,true_and,mem_range]
    exact ⟨fun ⟨j,h⟩ => h ▸ j.isLt,fun h => ⟨⟨i,h⟩,rfl⟩⟩
  unfold pref
  rw [←eq,sum_image Fin.val_injective.injOn]

/-- Expansion in the distinguished column, with j moved to the replaced slot. -/
def signed (X : Matrix (Fin m) (Fin n) B) (I : Fin r → Fin m)
    (J : Fin r → Fin n) (j : Fin n) : Fin n → B :=
  Pi.single j (X.submatrix I J).det +
    ∑ i, Pi.single (J i) (-(X.submatrix I (Function.update J i j)).det)

def cofs (X : Matrix (Fin m) (Fin n) B) (r : ℕ) : Submodule B (Fin n → B) :=
  Submodule.span B {v | ∃ (I : Fin r → Fin m) (J : Fin r → Fin n) (j : Fin n),
    Function.Injective I ∧ Function.Injective J ∧ (∀ i,J i≠j) ∧ v=signed X I J j}
end
end SmithJet
