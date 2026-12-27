import UnivInner419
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

theorem vord (x : J) : ∃ n ≤ N, ordEq x (τ^n) := by
  obtain ⟨n,hn,v,rfl⟩ := AToricPlateauVal419.power_normal_form k N x
  exact ⟨n,hn,unit_ord _ v⟩

def outer (k : Type) [Field k] (N u : ℕ) (x y : D k N) :=
  u≤N ∧ (t k N)^u ∣ x ∧ (t k N)^u ∣ y ∧
    (ordEq x ((t k N)^u) ∨ ordEq y ((t k N)^u))

theorem bound_ord {s : ℕ} (ho : outer k N u x y) (xx : τ^s ∣ x) (yy : τ^s ∣ y) :
    min N s ≤ u := by
  apply (pow_dvd k N s u).mp
  rcases ho.2.2.2 with h|h
  · exact xx.trans ((h _).mpr (dvd_refl _))
  · exact yy.trans ((h _).mpr (dvd_refl _))

theorem cancel {v w : J} {n m : ℕ} (ov : ordEq v (τ^n)) (hm : m≤N) (e : τ^m ∣ v*w) :
    τ^(m-n) ∣ w := by
  obtain ⟨l,hl,ol⟩ := vord k N w
  have h := (divides k N (show ordEq (τ^m) (τ^m) from fun _ => Iff.rfl)
    (mult_ord k N ov ol)).mp e
  rw [divides k N (show ordEq (τ^(m-n)) (τ^(m-n)) from fun _ => Iff.rfl) ol]
  omega

include hx hy oa ha in
theorem floor_q (ho : outer k N u x y)
    (full : A*(C-X*Y)=0) (kill : ArrKill x y A A C (τ^Q)) : 2*a≤u+Q := by
  obtain ⟨px,py,b⟩ := low_outer k N hx hy oa ha kill full
  have e (v : J) (hv : A ∣ τ^Q*v) : τ^(a+(a-Q)) ∣ A*v := by
    rw [pow_add]
    exact mul_dvd_mul ((oa _).mp (dvd_refl _))
      (cancel k N (fun _ => Iff.rfl : ordEq (τ^Q) (τ^Q)) ha ((oa _).mp hv))
  have he := bound_ord k N ho (hx.symm ▸ e _ px : τ^(a+(a-Q)) ∣ x)
    (hy.symm ▸ e _ py : τ^(a+(a-Q)) ∣ y)
  omega

include hx hy oa ha od in
theorem full_test (ho : outer k N u x y) (full : A*(C-X*Y)=0)
    (n : ℕ) :
    ArrKill x y A A C (τ^n) ↔ 2*a ≤ u+n ∧ N ≤ n+d := by
  obtain ⟨un,dx,dy,vis⟩ := ho
  rw [hx] at dx
  rw [hy] at dy
  have Xd := cancel k N oa un dx
  have Yd := cancel k N oa un dy
  have h (v : J) (hv : τ^(u-a) ∣ v) (e : 2*a≤u+n) : A ∣ τ^n*v := by
    rw [oa]
    exact dvd_trans (pow_dvd_pow τ (show a ≤ n+(u-a) by omega))
      (by rw [pow_add];exact mul_dvd_mul (dvd_refl _) hv)
  have p (e : 2*a≤u+n) : ArrKill x y A A C (τ^n) ↔ N≤n+d := by
    have ha' (v : J) (hv : A*v=0) : A ∣ τ^n*v :=
      h v (dvd_trans (pow_dvd_pow τ (show u-a≤N-a by omega)) ((polar k N oa ha v).mp hv)) e
    rw [arrow hx hy ⟨X,hx⟩ ⟨Y,hy⟩ full _ (h _ Xd e) (h _ Yd e) ha',full,←t_nil k N,
      divides k N (show ordEq (τ^N) (τ^N) from fun _ => Iff.rfl)
        (mult_ord k N (show ordEq (τ^n) (τ^n) from fun _ => Iff.rfl) od), min_self]
  constructor
  · intro k'
    have e := floor_q k N hx hy oa ha ⟨un,hx.symm ▸ dx,hy.symm ▸ dy,vis⟩ full k'
    exact ⟨e,(p e).mp k'⟩
  · exact fun ⟨e,j⟩ => (p e).mpr j
end OddAll419
