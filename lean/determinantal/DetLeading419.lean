import DetDiagonal419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

open AToricJetSpecialize419 AToricPlateauRing419
variable (k : Type) [Field k] (N : ℕ) (a : ι → ℕ)
local notation "J" => D k N
local notation "τ" => t k N

local notation "P₀" => Polynomial k
local notation "s₀" => (Polynomial.X : P₀)
local notation "ρ" => jetMk k N

theorem map_diag (b : ι → ℕ) :
    (ρ).mapMatrix (diagonal (fun i => s₀^(b i))) = diagJet k N b := by
  apply Matrix.ext;intro i j
  by_cases e : i=j
  · subst j
    change ρ (diagonal (fun i => s₀^(b i)) i i)=_
    rw [diagonal_apply_eq,diagJet,diagonal_apply_eq,map_pow];rfl
  · change ρ (diagonal (fun i => s₀^(b i)) i j)=_
    rw [diagonal_apply_ne _ e,map_zero,diagJet,diagonal_apply_ne _ e]

theorem leading (fin : ∀i,a i<N) (X : Matrix ι ι P₀)
    (e : (ρ).mapMatrix X = diagJet k N a) :
    ∃ U : P₀, X.det=s₀^(∑i,a i)*U ∧ Polynomial.constantCoeff U=1 := by
  let A := diagonal fun i => s₀^(a i)
  have step (i j : ι) : s₀^N ∣ X i j-A i j := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ρ (X i j-A i j)=0
    rw [map_sub,sub_eq_zero]
    exact congrFun (congrFun (e.trans (map_diag k N a).symm) i) j
  choose Z hZ using step
  let G : Matrix ι ι P₀ := fun i j => (1:Matrix ι ι P₀) i j+s₀^(N-a i)*Z i j
  have factor : X=A*G := by
    apply Matrix.ext;intro i j
    change X i j=(diagonal (fun i => s₀^(a i))*G) i j
    rw [diagonal_mul]
    change X i j=s₀^(a i)*((1:Matrix ι ι P₀) i j+s₀^(N-a i)*Z i j)
    rw [mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le (fin i).le]
    have d : s₀^(a i)*(1:Matrix ι ι P₀) i j=A i j := by
      by_cases f : i=j
      · subst j;simp [A]
      · simp [A,f]
    rw [d,←hZ,add_sub_cancel]
  have g : (Polynomial.constantCoeff (R:=k)).mapMatrix G=1 := by
    apply Matrix.ext;intro i j
    change Polynomial.constantCoeff ((1:Matrix ι ι P₀) i j+s₀^(N-a i)*Z i j)=_
    have b := fin i
    rw [map_add,map_mul,map_pow,show Polynomial.constantCoeff s₀=(0:k) by simp,zero_pow (by omega : N-a i≠0),
      zero_mul,add_zero]
    by_cases f : i=j
    · subst j;simp
    · simp [f]
  refine ⟨G.det,?_,by rw [RingHom.map_det,g,det_one]⟩
  rw [factor,det_mul]
  unfold A;rw [det_diagonal,Finset.prod_pow_eq_pow_sum]
end Det419
