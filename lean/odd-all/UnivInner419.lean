import UnivPivot419
noncomputable section
namespace OddAll419
open Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 800000
variable {R : Type} [CommRing R]

variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

variable {x y A C X Y : D k N} {a u d L Q : ℕ}
variable (hx : x=A*X) (hy : y=A*Y) (oa : ordEq A ((t k N)^a)) (ha : a ≤ N)
    (od : ordEq (C-X*Y) ((t k N)^d)) (hd : d≤N)

include hx hy in
theorem lower_residual {l : J} (h : ArrKill x y A A C l)
    (p : J) (hp : A*(C-X*Y)*p=0) : A*(C-X*Y) ∣ l*(C-X*Y)*p := by
  have cy : dif x y (C*A) A 0 (p,-(X*p))=0 := by
    rw [srcCycle hx (show A ∣ y from ⟨Y,hy⟩)]
    refine ⟨?_,by simp⟩
    linear_combination hp-X*p*hy
  have e := ((tgtBoundary hy (show A ∣ x from ⟨X,hx⟩) _).mp (h _ cy)).1
  rw [show C*A-x*Y=A*(C-X*Y) by linear_combination -Y*hx] at e
  change A*(C-X*Y) ∣ l*(C*p+0*(-(X*p)))+Y*(l*(0*p+1*(-(X*p)))) at e
  convert e using 1
  ring

include hx hy oa od in
theorem low_q (h : ArrKill x y A A C (τ^Q)) :
    min N (a+d) ≤ Q+d+(N-min N (a+d)) := by
  let β := min N (a+d)
  have e := mult_ord k N oa od
  have p : A*(C-X*Y)*τ^(N-β)=0 := by
    have hh := (e _).mp (dvd_refl _)
    obtain ⟨p,hp⟩ := hh
    rw [hp,mul_comm _ p,mul_assoc,←pow_add,t_power_zero k (show N≤a+d+(N-β) by
      unfold β;omega),mul_zero]
  have ht (n : ℕ) : ordEq (τ^n) (τ^n) := fun _ => Iff.rfl
  exact (divides k N e (mult_ord k N (mult_ord k N (ht Q) od) (ht (N-β)))).mp
    (lower_residual k N hx hy h _ p)

include hx hy oa ha in
theorem low_outer (h : ArrKill x y A A C (τ^Q)) (full : A*(C-X*Y)=0) :
    A ∣ τ^Q*X ∧ A ∣ τ^Q*Y ∧ 2*a ≤ N+Q := by
  have ax : A ∣ x := ⟨X,hx⟩
  have ay : A ∣ y := ⟨Y,hy⟩
  let v := τ^(N-a)
  have av := (polar k N oa ha v).mpr (dvd_refl _)
  have hv : dif x y (C*A) A 0 (0,v)=0 := by
    rw [srcCycle hx ay]
    exact ⟨by simp,by simpa using av⟩
  have ee := (tgtBoundary hy ax _).mp (h _ hv)
  have ez : C*A-x*Y=0 := by linear_combination full-Y*hx
  change (C*A-x*Y) ∣ τ^Q*(C*0+0*v)+Y*(τ^Q*(0*0+1*v)) ∧
    A ∣ τ^Q*(0*0+1*v) at ee
  simp only [ez,mul_zero,zero_mul,one_mul,zero_add,zero_dvd_iff] at ee
  refine ⟨lower hx hy ax ay full _ h,?_,?_⟩
  · rw [oa,←Nat.sub_sub_self ha,←ann k N _ (Nat.sub_le N a)]
    change v*(τ^Q*Y)=0
    linear_combination ee.1
  · have e := (oa _).mp ee.2
    unfold v at e
    rw [←pow_add,dvd_pow_iff k N _ _ ha] at e
    omega

include hx hy oa ha od in
theorem inner_length (hs : ∀ l, EndKill x y (C*A) A (τ^l) ↔ L≤l) :
    L=min N (a+d) - (N-a) := by
  have en (l : ℕ) : L≤l ↔ min N (a+d) ≤ N-a+l := by
    rw [←hs,(end_tests (C:=C) k N hx hy ⟨X,hx⟩ ⟨Y,hy⟩ oa oa ha ha l).1,
      mult_ord k N oa od,pow_dvd]
  have h₁ := en L
  have h₂ := en (min N (a+d) - (N-a))
  omega
end OddAll419
