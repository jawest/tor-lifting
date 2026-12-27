import EvenOrder419

namespace EvenPrecision419
open OddCentral419 OddJetOrders419 EvenMiddle419 EvenCut419 EvenCycles419
universe u
variable {k : Type u} [Field k] {N i v : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "S" => PowerSeries k
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N
open EvenOrder419

def Lifts (x y z : J) (i m : ℕ) :=
  ∃ f g h : S, π f=x ∧ π g=y ∧ π h=z ∧ T^m ∣ f*g-h^(2*i)

def Formal (x y z : J) (i : ℕ) :=
  ∃ f g h : S, π f=x ∧ π g=y ∧ π h=z ∧ f*g=h^(2*i)

/-- The exponent, its universal lift test, and independence of representatives. -/
def Profile (x y z : J) (i v e : ℕ) : Prop :=
  e≤v ∧ (∀ l, middle x y z i l ↔ e≤l) ∧
  (Formal x y z i ↔ e=v) ∧
  (∀ m, Lifts x y z i m ↔ e=v ∨ m≤N+e) ∧
  ∀ f g h : S, π f=x → π g=y → π h=z →
      ∀ d≤v, T^(N+d) ∣ f*g-h^(2*i) ↔ d≤e

theorem profile_unique {x y z : J} {a b : ℕ}
    (f : Profile x y z i v a) (g : Profile x y z i v b) : a=b :=
  le_antisymm ((f.2.1 b).mp ((g.2.1 b).mpr le_rfl)) ((g.2.1 a).mp ((f.2.1 a).mpr le_rfl))

/-- Determinants agree through precision N+v. Factor the difference of
squares of i-th powers, so no division by 2 or i is involved. -/
theorem invariant {x y z f g h : S} (hv : v≤N) (hx : T^v ∣ x)
    (hy : T^v ∣ y) (hz : T^v ∣ z^i)
    (fx : π f=π x) (gy : π g=π y) (hz' : π h=π z) :
    T^(N+v) ∣ (f*g-h^(2*i))-(x*y-z^(2*i)) := by
  obtain ⟨a,ha⟩ := (cut_eq _ _).mp fx
  obtain ⟨b,hb⟩ := (cut_eq _ _).mp gy
  obtain ⟨c,hc⟩ := ((cut_eq _ _).mp hz').trans (sub_dvd_pow_sub_pow h z i)
  obtain ⟨d,hd⟩ := hx
  obtain ⟨e,he⟩ := hy
  obtain ⟨p,hp⟩ := hz
  obtain ⟨s,hs⟩ := pow_dvd_pow T hv
  rw [mul_comm 2 i,pow_mul h,pow_mul z,pow_add]
  refine ⟨d*b+e*a-2*p*c+s*(a*b-c^2),?_⟩
  rw [sub_eq_iff_eq_add.mp ha,sub_eq_iff_eq_add.mp hb,sub_eq_iff_eq_add.mp hc,hd,he,hp,hs]
  ring

theorem correct {p r : S} (U : Sˣ) (hp : p=T^v*↑U) (hr : T^(N+v) ∣ p*r) :
    T^N ∣ r := by
  rw [hp,pow_add,mul_comm (T^N),mul_assoc,mul_dvd_mul_iff_left
    (pow_ne_zero _ PowerSeries.X_ne_zero),U.isUnit.dvd_mul_left] at hr
  exact hr

theorem finish {x y z : S} (hv : v≤N) (hx : T^v ∣ x)
    (hy : T^v ∣ y) (hz : T^v ∣ z^i)
    (fix : T^(N+v) ∣ x*y-z^(2*i) → Formal (π x) (π y) (π z) i)
    {e : ℕ} (he : e≤v) (kills : ∀ l, middle (π x) (π y) (π z) i l ↔ e≤l)
    (order : ∀ d≤v, T^(N+d) ∣ x*y-z^(2*i) ↔ d≤e) :
    Profile (π x) (π y) (π z) i v e := by
  have reps (f g h : S) (fx : π f=π x) (gy : π g=π y) (hz' : π h=π z) (d) (hd : d≤v) :
      T^(N+d) ∣ f*g-h^(2*i) ↔ d≤e := by
    have c := (pow_dvd_pow T (Nat.add_le_add_left hd N)).trans (invariant hv hx hy hz fx gy hz')
    rw [←order d hd]
    exact ⟨fun t => (dvd_sub_right t).mp c,fun t => (dvd_sub_left t).mp c⟩
  have full : Formal (π x) (π y) (π z) i ↔ e=v := by
    constructor
    · rintro ⟨f,g,h,a,b,c,d⟩
      exact le_antisymm he ((reps f g h a b c v le_rfl).mp (by rw [d,sub_self];exact dvd_zero _))
    intro q
    exact fix ((order v le_rfl).mpr q.ge)
  refine ⟨he,kills,full,?_,reps⟩
  intro m
  constructor
  · rintro ⟨f,g,h,a,b,c,d⟩
    by_cases hv' : e=v
    · exact Or.inl hv'
    right
    by_contra t
    have contra := (reps f g h a b c (e+1) (by omega)).mp
      ((pow_dvd_pow T (by omega : N+(e+1)≤m)).trans d)
    omega
  rintro (q|q)
  · obtain ⟨f,g,h,a,b,c,d⟩ := full.mpr q
    exact ⟨f,g,h,a,b,c,by rw [d,sub_self];exact dvd_zero _⟩
  exact ⟨x,y,z,rfl,rfl,rfl,(pow_dvd_pow T q).trans ((order e he).mpr le_rfl)⟩

#print axioms invariant
#print axioms profile_unique
#print axioms finish
end EvenPrecision419

