import AsymArrow419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

def ordEq (a b : R) := ∀ v : R, a ∣ v ↔ b ∣ v

theorem unit_ord (a : R) (w : Rˣ) : ordEq (a * w.val) a := by
  intro v
  exact ⟨dvd_trans (dvd_mul_right _ _), fun ⟨u,hu⟩ =>
    ⟨↑w⁻¹*u,by rw [←mul_assoc,mul_assoc a (w:R),Units.mul_inv,mul_one,hu]⟩⟩

variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

variable {a b : ℕ} {x y A B C X Y : AToricJetSpecialize419.D k N}

theorem polar (ob : ordEq B (τ^b)) (hb : b ≤ N) (v : J) :
    B*v=0 ↔ τ^(N-b) ∣ v := by
  rw [←ann k N b hb]
  constructor
  · intro h
    obtain ⟨q,hq⟩ := (ob _).mpr (dvd_refl _)
    rw [hq,mul_comm B q,mul_assoc,h,mul_zero]
  · intro h
    obtain ⟨q,hq⟩ := (ob _).mp (dvd_refl _)
    rw [hq,mul_comm _ q,mul_assoc,h,mul_zero]

theorem end_test (hx : x=B*X) (by' : B ∣ y) (ob : ordEq B (τ^b)) (hb : b ≤ N)
    (l : ℕ) : EndKill x y (C*A) B (τ^l) ↔ (C*A-y*X) ∣ τ^(N-b+l) := by
  rw [endpoint hx by',pow_add,mul_comm (τ^(N-b))]
  constructor
  · exact fun h => h.2 _ ((polar k N ob hb _).mpr (dvd_refl _))
  · intro h
    constructor
    · intro p hp
      rw [ob,←Nat.sub_sub_self hb,←ann k N _ (Nat.sub_le N b),←mul_assoc,
        mul_comm (τ^(N-b))]
      obtain ⟨c,hc⟩ := h
      rw [hc,mul_comm _ c,mul_assoc,hp,mul_zero]
    · intro v hv
      obtain ⟨u,hu⟩ := (polar k N ob hb _).mp hv
      rw [hu,←mul_assoc]
      exact dvd_mul_of_dvd_left h _

theorem end_tests (hx : x=B*X) (hy : y=A*Y) (ax : A ∣ x) (by' : B ∣ y)
    (oa : ordEq A (τ^a)) (ob : ordEq B (τ^b)) (ha : a ≤ N) (hb : b ≤ N) (l : ℕ) :
    (EndKill x y (C*A) B (τ^l) ↔ A*(C-X*Y) ∣ τ^(N-b+l)) ∧
    (EndKill x y A (C*B) (τ^l) ↔ B*(C-X*Y) ∣ τ^(N-a+l)) := by
  have p : C*A-y*X=A*(C-X*Y) := by linear_combination -X*hy
  have q : C*B-x*Y=B*(C-X*Y) := by linear_combination -Y*hx
  rw [end_test k N hx by' ob hb l,p,
    show EndKill x y A (C*B) (τ^l) ↔ EndKill y x (C*B) A (τ^l) from ⟨swap _ _ _ _ _,swap _ _ _ _ _⟩,
    end_test k N hy ax oa ha l,q]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem cutoff (d : J) (j : ℕ) (hj : 0<j) (hj' : j≤N) :
    (¬d ∣ τ^(N-j+(j-1))) ↔ d=0 := by
  rw [show N-j+(j-1)=N-1 by omega]
  obtain ⟨n,hn,w,rfl⟩ := AToricPlateauVal419.power_normal_form k N d
  rw [unit_ord, dvd_pow_iff k N _ _ hn]
  constructor
  · intro h
    rw [show n=N by omega,t_nil,zero_mul]
  · intro h e
    have : (0:J) ∣ τ^(N-1) := by rw [←h,unit_ord,dvd_pow_iff k N _ _ hn];exact e
    have hh : τ^N ∣ τ^(N-1) := by rw [t_nil];exact this
    have := (dvd_pow_iff k N N (N-1) le_rfl).mp hh
    omega

end Asym419
