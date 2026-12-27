import UnivCentral419
import UnivShift419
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

local notation "P" => Polynomial k
local notation "s₀" => (Polynomial.X : Polynomial k)
local notation "ρ" => jetMk k N

variable {x y A C : Polynomial k} {a u d L Q : ℕ}

theorem outer_transfer (hu : u≤N) (ox : ordEq (ρ x) (τ^u)) (oy : τ^u ∣ ρ y)
    (Z : J) (hz : ρ A=ρ x*Z) (jet : ρ x*ρ y=ρ A*(ρ C*ρ A))
    (hs : ∀ l, L≤l ↔ ρ y-ρ C*ρ A*Z ∣ τ^(N-u+l))
    (hq : ∀ l, Q≤l ↔ ρ y-ρ C*ρ A*Z ∣ τ^(N-u+l)) (s : ℕ) (su : s≤u) :
    s₀^(N+s) ∣ x*y-C*A*A ↔ Q+s≤2*L := by
  obtain ⟨d,hd,od⟩ := vord k N (ρ y-ρ C*ρ A*Z)
  have h : N≤u+d := by
    have xe : ρ x*(ρ y-ρ C*ρ A*Z)=0 := by
      rw [mul_sub,jet,hz];ring
    have f := (mult_ord k N ox od _).mpr (dvd_refl _)
    rw [xe,zero_dvd_iff] at f
    exact (dvd_pow_iff k N N _ le_rfl).mp (by rw [f];exact dvd_zero _)
  rw [exterior N hu h (L:=L) (Q:=Q)
    (fun l => by rw [hs,od,dvd_pow_iff k N _ _ hd])
    (fun l => by rw [hq,od,dvd_pow_iff k N _ _ hd]) s]
  have dx := (low_div k N hu).mpr ((ox _).mp (dvd_refl _))
  have da : s₀^u ∣ A := (low_div k N hu).mpr (by rw [hz];exact dvd_mul_of_dvd_left ((ox _).mp (dvd_refl _)) _)
  by_cases hi : u=N
  · subst u
    have uy : τ^N ∣ ρ y-ρ C*ρ A*Z := dvd_sub oy (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right ((low_div k N le_rfl).mp da) _) _)
    have nd := (dvd_pow_iff k N N d le_rfl).mp (uy.trans ((od _).mpr (dvd_refl _)))
    rw [pow_add]
    exact iff_of_true (dvd_sub (mul_dvd_mul dx ((pow_dvd_pow _ su).trans
      ((low_div k N le_rfl).mpr oy))) (mul_dvd_mul (dvd_mul_of_dvd_right da _)
        ((pow_dvd_pow _ su).trans da))) (by omega)
  let V := rep k N Z
  have hv : ρ V=Z := rep_spec k N Z
  have err : s₀^(N+s) ∣ C*A*(A-x*V) := by
    rw [pow_add,mul_comm (C*A)]
    exact mul_dvd_mul ((jetker k N _).mp (by rw [map_sub,map_mul,hv,hz,sub_self]))
      (dvd_mul_of_dvd_right ((pow_dvd_pow _ su).trans da) _)
  rw [show x*y-C*A*A=x*(y-C*A*V)-C*A*(A-x*V) by ring,dvd_sub_left err]
  exact product k N (by omega) ox (d:=d) (by rw [map_sub,map_mul,map_mul,hv];exact od) s su

theorem inner_transfer (ho : outer k N u (ρ x) (ρ y))
    (div : ρ C ∣ ρ A) (oa : ordEq (ρ A) (τ^a)) (au : a<u)
    (X Y : J) (hx : ρ x=ρ A*X) (hy : ρ y=ρ A*Y)
    (od : ordEq (ρ C-X*Y) (τ^d)) (s : ℕ) (su : s≤u) :
    s₀^(N+s) ∣ x*y-C*A*A ↔ N+s≤2*a+d := by
  have hu := ho.1
  have safe : s≤2*a ∨ d<N := by
    by_cases h : d<N
    · exact .inr h
    have he := (od _).mp (dvd_refl _)
    rw [t_power_zero k (le_of_not_gt h),zero_dvd_iff,sub_eq_zero] at he
    have dx : τ^(u-a) ∣ X := cancel k N oa hu (by rw [←hx];exact ho.2.1)
    have dc : τ^(u-a) ∣ ρ C := by rw [he];exact dvd_mul_of_dvd_left dx _
    have := (dvd_pow_iff k N (u-a) a (by omega)).mp
      ((dc.trans div).trans ((oa _).mpr (dvd_refl _)))
    omega
  let V := rep k N X
  let W := rep k N Y
  have hv : ρ V=X := rep_spec k N X
  have hw : ρ W=Y := rep_spec k N Y
  have err : s₀^(N+s) ∣ (A*V-x)*y+(A*W-y)*(A*V) := by
    rw [pow_add]
    apply dvd_add
    · exact mul_dvd_mul ((jetker k N _).mp (by rw [map_sub,map_mul,hv,←hx,sub_self]))
        ((pow_dvd_pow _ su).trans ((low_div k N hu).mpr ho.2.2.1))
    · exact mul_dvd_mul ((jetker k N _).mp (by rw [map_sub,map_mul,hw,←hy,sub_self]))
        ((pow_dvd_pow _ su).trans ((low_div k N hu).mpr (by rw [map_mul,hv,←hx];exact ho.2.1)))
  rw [dvd_sub_comm,show C*A*A-x*y=A*A*(C-V*W)+((A*V-x)*y+(A*W-y)*(A*V)) by ring,
    dvd_add_left err]
  exact square k N (by omega) oa (d:=d) (by rw [map_sub,map_mul,hv,hw];exact od) s safe
end OddAll419
