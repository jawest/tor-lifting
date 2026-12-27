import DetLeading419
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

def reaches (Y : Matrix ι ι J) (M : ℕ) :=
  ∃ X : Matrix ι ι P₀, (ρ).mapMatrix X=Y ∧ s₀^M∣X.det

def polynomialArc (Y : Matrix ι ι J) :=
  ∃ X : Matrix ι ι P₀, (ρ).mapMatrix X=Y ∧ X.det=0

theorem any_preimage (U : Matrix ι ι J) :
    ∃ V : Matrix ι ι P₀, (ρ).mapMatrix V=U :=
  ⟨U.map (rep k N), Matrix.ext fun _ _ => rep_spec k N _⟩

theorem normal (Y : Matrix ι ι J) (P Q : (Matrix ι ι J)ˣ)
    (e : Y=P.val*diagJet k N a*Q.val) (M : ℕ) :
    reaches k N Y M ↔ reaches k N (diagJet k N a) M := by
  have move (A B : Matrix ι ι J) (U V : Matrix ι ι J) (eq : B=U*A*V)
      (f : reaches k N A M) : reaches k N B M := by
    obtain ⟨X,h,d⟩ := f
    obtain ⟨U',r⟩ := any_preimage k N U
    obtain ⟨V',s⟩ := any_preimage k N V
    refine ⟨U'*X*V',by rw [map_mul,map_mul,h,r,s,eq],?_⟩
    rw [det_mul,det_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
  refine ⟨move _ _ P.inv Q.inv ?_,move _ _ P.val Q.val e⟩
  rw [e,←Matrix.mul_assoc,←Matrix.mul_assoc,P.inv_val,Matrix.one_mul,Matrix.mul_assoc,Q.val_inv,Matrix.mul_one]

variable (Y : Matrix ι ι (D k N)) (P Q : (Matrix ι ι (D k N))ˣ)
  (e : Y=P.val*diagJet k N a*Q.val)
include e in
theorem visible (fin : ∀i,a i<N) (M : ℕ) :
    reaches k N Y M ↔ M≤∑i,a i := by
  rw [normal k N a Y P Q e]
  constructor
  · rintro ⟨X,redX,d⟩
    obtain ⟨U,b,r⟩ := leading k N a fin X redX
    by_contra! h
    have bad := (pow_dvd_pow _ h).trans d
    rw [b,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)] at bad
    obtain ⟨V,rfl⟩ := bad
    rw [map_mul,show Polynomial.constantCoeff s₀=(0:k) by simp,zero_mul] at r
    exact zero_ne_one r
  · intro h
    refine ⟨_,map_diag k N a,?_⟩
    rw [det_diagonal,Finset.prod_pow_eq_pow_sum];exact pow_dvd_pow _ h

include e in
theorem zero_column {p : ι} (z : a p=N) : polynomialArc k N Y := by
  obtain ⟨P',r⟩ := any_preimage k N P.val
  obtain ⟨Q',s⟩ := any_preimage k N Q.val
  let b : ι → P₀ := fun i => if i=p then 0 else s₀^(a i)
  have q : (ρ).mapMatrix (diagonal b)=diagJet k N a := by
    rw [←map_diag]
    apply Matrix.ext;intro i j
    change ρ (diagonal b i j)=ρ (diagonal (fun i => s₀^(a i)) i j)
    by_cases w : i=j
    · subst j;rw [diagonal_apply_eq,diagonal_apply_eq]
      unfold b;split
      · subst i;rw [map_zero,z,map_pow,show ρ s₀=τ from rfl,t_nil]
      · rfl
    · simp [w]
  refine ⟨P'*diagonal b*Q',by rw [map_mul,map_mul,r,s,q,e],?_⟩
  rw [det_mul,det_mul,det_diagonal,Finset.prod_eq_zero (Finset.mem_univ p)
    (show b p=0 by simp [b]),mul_zero,zero_mul]
end Det419
