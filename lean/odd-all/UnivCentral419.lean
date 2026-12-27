import UnivBounds419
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

variable {x y A C X Y : AToricJetSpecialize419.D k N} {a u d L Q : ℕ}
variable (hx : x=A*X) (hy : y=A*Y) (oa : ordEq A ((t k N)^a)) (ha : a ≤ N)
    (od : ordEq (C-X*Y) ((t k N)^d)) (hd : d≤N)

include hx hy oa ha od hd in
theorem central (ho : outer k N u x y) (jet : x*y=A*(C*A))
    (hs : ∀ l, EndKill x y (C*A) A (τ^l) ↔ L≤l)
    (hq : ∀ l, ArrKill x y A A C (τ^l) ↔ Q≤l) (s : ℕ) (su : s≤u) :
    Q+s≤2*L ↔ N+s≤2*a+d := by
  have fl : N≤a+a+d := by
    have e : A*A*(C-X*Y)=0 := by
      rw [hx,hy] at jet
      linear_combination -jet
    have f := (mult_ord k N (mult_ord k N oa oa) od _).mpr (dvd_refl _)
    rw [e,zero_dvd_iff] at f
    exact (dvd_pow_iff k N N _ le_rfl).mp (by rw [f];exact dvd_zero _)
  have len := inner_length k N hx hy oa ha od hs
  have ql := (hq L).mp (image_le ((hs L).mpr le_rfl))
  by_cases plateau : N≤a+d
  · have full : A*(C-X*Y)=0 := by
      have e := (mult_ord k N oa od _).mp (dvd_refl _)
      rw [t_power_zero k plateau,zero_dvd_iff] at e
      exact e
    have bounds (n : ℕ) := (hq n).symm.trans (full_test k N hx hy oa ha od ho full n)
    have b₀ := bounds Q
    have b₁ := bounds (2*a-s)
    omega
  · have f := low_q k N hx hy oa od ((hq Q).mpr le_rfl)
    omega

theorem exterior (hu : u≤N) (jet : N≤u+d)
    (hs : ∀ l, L≤l ↔ d≤N-u+l) (hq : ∀ l, Q≤l ↔ d≤N-u+l) (s : ℕ) :
    Q+s≤2*L ↔ N+s≤u+d := by
  have h₁ := hs L
  have h₂ := hs (d-(N-u))
  have h₃ := hq Q
  have h₄ := hq (d-(N-u))
  omega
end OddAll419
