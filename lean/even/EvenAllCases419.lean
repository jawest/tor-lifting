import EvenInner419

namespace EvenAllCases419
open OddCentral419 OddJetOrders419 EvenMiddle419 EvenCut419 EvenCycles419
open EvenOrder419 EvenPrecision419 EvenSide419 EvenVisible419 EvenRead419
universe u
variable {k : Type u} [Field k] {N i v : ℕ}
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "S" => PowerSeries k
local notation "J" => B k N
local notation "τ" => t k N
local notation "π" => cut k N

theorem strict {x y z : J} (hx : τ^(v+1) ∣ x) (hy : τ^(v+1) ∣ y)
    (hz : Visible (z^i) v) (jet : x*y=z^(2*i)) :
    N≤v+v ∧ Profile x y z i v (v+v-N) := by
  obtain ⟨f,rfl⟩ := representative x
  obtain ⟨g,rfl⟩ := representative y
  obtain ⟨h,rfl⟩ := representative z
  obtain ⟨U,e⟩ := hz.rep (f:=h^i) (map_pow π h i)
  refine EvenInner419.strictRep hz.bound U e ((cut_dvd hz.bound f).mp hx)
    ((cut_dvd hz.bound g).mp hy) ?_
  apply (cut_eq _ _).mp
  rw [map_mul,map_pow,jet]

/-- If all three matrix entries vanish, the power-series lift can keep any
representative of z. No condition on its leading coefficient is needed. -/
theorem hidden {z : S} (w : T^N ∣ z^i) :
    ∃ y : S, π y=0 ∧ T^N*y=z^(2*i) ∧ Profile 0 0 (π z) i N N := by
  obtain ⟨b,hb⟩ := w
  let y := T^N*b^2
  have h : T^N*y=z^(2*i) := by rw [mul_comm 2 i,pow_mul,hb];unfold y;ring
  have a : π (T^N)=0 := by rw [map_pow,cut_X,nil]
  have c : π y=0 := by rw [show y=T^N*b^2 by rfl,map_mul,a,zero_mul]
  obtain ⟨e,p,_⟩ := pivot (N:=N) (i:=i) le_rfl (dvd_refl (T^N))
    (show T^N ∣ y from dvd_mul_right _ _) ⟨b,hb⟩ 1 (Or.inl (mul_one _).symm)
    (by rw [h,sub_self];exact dvd_zero _)
  have en := p.2.2.1.mp ⟨T^N,y,z,rfl,rfl,rfl,h⟩
  rw [a,c,en] at p
  exact ⟨y,c,h,p⟩

theorem zero_profile {z : J} (hz : z^i=0) : Profile 0 0 z i N N := by
  obtain ⟨h,rfl⟩ := representative z
  have w : T^N ∣ h^i := by
    rw [←cut_dvd (le_refl N),map_pow,hz];exact dvd_zero _
  exact (hidden w).choose_spec.2.2

/-- Bounded content is the greatest entry-divisibility order in [0,N]. -/
def Cap (A : M J) (p : ℕ) : Prop :=
  p≤N ∧ ∀ n≤N, Content A (τ^n) ↔ n≤p

theorem all_content {A : M J} (h : Cap A v) (n : ℕ) :
    Content A (τ^n) ↔ min n N≤v := by
  rcases le_total n N with l|l
  · rw [min_eq_left l,h.2 n l]
  rw [min_eq_right l,show τ^n=τ^N by rw [(zero_iff k N _).mpr l,nil],h.2 N le_rfl]

theorem cap_unique {A : M J} {v' : ℕ} (h : Cap A v) (g : Cap A v') : v=v' :=
  le_antisymm ((g.2 _ h.1).mp ((h.2 _ h.1).mpr le_rfl))
    ((h.2 _ g.1).mp ((g.2 _ g.1).mpr le_rfl))

theorem cases {x y z : J} (cap : Cap (square x y (z^i)) v) (jet : x*y=z^(2*i)) :
    ∃! e, Profile x y z i v e := by
  obtain ⟨hx,hy,hz⟩ := (content_iff _ _ _ _).mp ((cap.2 v cap.1).mpr le_rfl)
  rcases cap.1.eq_or_lt with h|h
  · subst v
    rw [nil,zero_dvd_iff] at hx hy hz
    subst x y
    have g := zero_profile hz
    exact ⟨N,g,fun _ p => profile_unique p g⟩
  by_cases fx : τ^(v+1) ∣ x
  · by_cases fy : τ^(v+1) ∣ y
    · have w : Visible (z^i) v := ⟨hz,fun f => by
        have := (cap.2 (v+1) h).mp ((content_iff _ _ _ _).mpr ⟨fx,fy,f⟩)
        omega⟩
      have g := (strict fx fy w jet).2
      exact ⟨_,g,fun _ p => profile_unique p g⟩
    exact criterion hx hy hz (Or.inr ⟨hy,fy⟩) jet
  exact criterion hx hy hz (Or.inl ⟨hx,fx⟩) jet

#print axioms all_content
#print axioms hidden
#print axioms cases
end EvenAllCases419
