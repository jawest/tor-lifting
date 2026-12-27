import AsymProfile419
noncomputable section
namespace OddAll419
open Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 800000
variable {R : Type} [CommRing R]

theorem cols {x y a b l : R} (h : EndKill x y a b l) : EndKill b a y x l := by
  intro v hv
  have e : -y*v.1+ -a*v.2=0 := congrArg Prod.fst hv
  have f : b*v.1+x*v.2=0 := congrArg Prod.snd hv
  obtain ⟨p,hp⟩ := h (v.2,v.1) (by
    change (-a*v.2+ -y*v.1,x*v.2+b*v.1)=((0:R),0)
    apply Prod.ext
    · dsimp;linear_combination e
    · dsimp;linear_combination f)
  have e' : b*p.1+y*p.2=l*v.2 := congrArg Prod.fst hp
  have f' : -x*p.1+ -a*p.2=l*v.1 := congrArg Prod.snd hp
  refine ⟨(-p.1,-p.2),?_⟩
  change (x*(-p.1)+a*(-p.2),-b*(-p.1)+ -y*(-p.2))=(l*v.1,l*v.2)
  apply Prod.ext
  · dsimp;linear_combination f'
  · dsimp;linear_combination e'

theorem image_le {x y A C l : R} (h : EndKill x y (C*A) A l) :
    ArrKill x y A A C l := by
  intro v hv
  obtain ⟨p,hp⟩ := h v hv
  have e : A*p.1+y*p.2=l*v.1 := congrArg Prod.fst hp
  have f : -x*p.1+ -(C*A)*p.2=l*v.2 := congrArg Prod.snd hp
  refine ⟨(p.1,C*p.2),?_⟩
  change (C*A*p.1+y*(C*p.2),-x*p.1+ -A*(C*p.2)) =
    (l*(C*v.1+0*v.2),l*(0*v.1+1*v.2))
  apply Prod.ext
  · dsimp;linear_combination C*e
  · dsimp;linear_combination f

variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

variable {x y A C Z : D k N} {u : ℕ}

theorem outer_x (ox : ordEq x (τ^u)) (hu : u≤N) (hz : A=x*Z) (l : ℕ) :
    (EndKill x y (C*A) A (τ^l) ↔ (y-C*A*Z) ∣ τ^(N-u+l)) ∧
    (ArrKill x y A A C (τ^l) ↔ (y-C*A*Z) ∣ τ^(N-u+l)) := by
  have e : EndKill x y (C*A) A (τ^l) ↔ (y-C*A*Z) ∣ τ^(N-u+l) := by
    rw [show EndKill x y (C*A) A (τ^l) ↔ EndKill A (C*A) y x (τ^l) from ⟨cols,cols⟩]
    simpa only [one_mul] using end_test k N (C:=1) (A:=y) hz
      (dvd_mul_of_dvd_right (show x ∣ A from ⟨Z,hz⟩) C) ox hu l
  refine ⟨e,fun h => ?_,fun h => image_le (e.mpr h)⟩
  obtain ⟨d,hd,w,hw⟩ := AToricPlateauVal419.power_normal_form k N (y-C*A*Z)
  let a := τ^(N-d)
  have ea : (y-C*A*Z)*a=0 :=
    (polar k N (show ordEq (y-C*A*Z) (τ^d) by rw [hw];exact unit_ord _ _) hd a).mpr (dvd_refl _)
  obtain ⟨p,hp⟩ := h (-Z*a,a) (by
    change (-(C*A)*(-Z*a)+ -y*a,x*(-Z*a)+A*a)=((0:J),0)
    apply Prod.ext
    · dsimp;linear_combination -ea
    · dsimp;linear_combination a*hz)
  have he : -x*p.1+ -A*p.2=τ^l*(0*(-Z*a)+1*a) := congrArg Prod.snd hp
  have e' : x ∣ τ^l*a := ⟨-p.1-Z*p.2,by linear_combination -he-p.2*hz⟩
  unfold a at e'
  rw [ox,←pow_add,dvd_pow_iff k N _ _ hu] at e'
  rw [hw,unit_ord,dvd_pow_iff k N _ _ hd]
  omega

theorem outer_y (oy : ordEq y (τ^u)) (hu : u≤N) (hz : A=y*Z) (l : ℕ) :
    (EndKill x y (C*A) A (τ^l) ↔ (x-C*A*Z) ∣ τ^(N-u+l)) ∧
    (ArrKill x y A A C (τ^l) ↔ (x-C*A*Z) ∣ τ^(N-u+l)) := by
  have e : EndKill x y (C*A) A (τ^l) ↔ (x-C*A*Z) ∣ τ^(N-u+l) := by
    rw [show EndKill x y (C*A) A (τ^l) ↔ EndKill A (C*A) y x (τ^l) from ⟨cols,cols⟩,
      show EndKill A (C*A) y x (τ^l) ↔ EndKill (C*A) A x y (τ^l)
        from ⟨swap _ _ _ _ _,swap _ _ _ _ _⟩]
    have e' : C*A=y*(C*Z) := by rw [hz];ring
    have m := end_test k N (C:=1) (A:=x) e' (show y ∣ A from ⟨Z,hz⟩) oy hu l
    rw [one_mul,show A*(C*Z)=C*A*Z by ring] at m
    exact m
  refine ⟨e,fun h => ?_,fun h => image_le (e.mpr h)⟩
  let a := τ^(N-u)
  have ey := (polar k N oy hu a).mpr (dvd_refl _)
  obtain ⟨p,hp⟩ := h (0,a) (by
    change (-(C*A)*0+ -y*a,x*0+A*a)=((0:J),0)
    apply Prod.ext
    · dsimp;linear_combination -ey
    · dsimp;linear_combination a*hz+Z*ey)
  have e₁ : C*A*p.1+y*p.2=τ^l*(C*0+0*a) := congrArg Prod.fst hp
  have e₂ : -x*p.1+ -A*p.2=τ^l*(0*0+1*a) := congrArg Prod.snd hp
  rw [pow_add,mul_comm (τ^(N-u))]
  refine ⟨-p.1,?_⟩
  change τ^l*a=_
  linear_combination -e₂-Z*e₁-p.2*hz

end OddAll419
