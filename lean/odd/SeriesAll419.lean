import SeriesVal419
import OddDiagram419

noncomputable section
namespace OddSeries419
open OddCentral419 OddThreshold419 AToricPlateauRing419
open AToricJetSpecialize419 (D t t_power_zero)
set_option maxHeartbeats 190000
variable (k : Type) [Field k] {N i s c u b d : ℕ}
local notation "τ" => t k N
local notation "J" => D k N

section
variable {R : Type} [CommRing R]
/-- Actual signed d₁, d₂ of the ideal (x,a), with complementary factor b. -/
def pair (x y a b : R) : M R × M R :=
  (!![-a,-y;x,b], !![b,y;-x,-a])

def same (r r' : M R × M R) := Nonempty (AlternatingIso r.1 r.2 r'.1 r'.2)

open OddDiagram419 (trans symm)

theorem both_models {p X Y W Z : R} (g : p*(Z-X*Y)=0) (h : p*(Z-X*W)=0) :
    same (pair (p*X) (p*Y) p (p*Z)) (pair (p*X) (p*W) p (p*Z)) ∧
    same (pair (p*X) (p*Y) (p*Z) p) (pair (p*X) (p*W) (p*Z) p) := by
  have a := trans (above_plateau _ _ _ _ g) (symm (above_plateau _ _ _ _ h))
  have b := trans (below_plateau _ _ _ _ g) (symm (below_plateau _ _ _ _ h))
  unfold above aboveAdj at a
  unfold below belowAdj at b
  simp only [neg_mul p Y,neg_mul p W,neg_mul p X,neg_mul p Z] at a b
  exact ⟨⟨a⟩,⟨b⟩⟩

end
variable (q : Bounds i s c u b d N)

def agree {R : Type} [CommRing R] (x y y' z : R) (m j : ℕ) :=
  same (pair x y (z^j) (z^(m-j))) (pair x y' (z^j) (z^(m-j)))

include q in
theorem complementary (j : ℕ) (hj : j ≤ i) :
    agree (τ^u) (τ^b) (τ^b+τ^d) (τ^c) (2*i+1) j ∧
    agree (τ^u) (τ^b) (τ^b+τ^d) (τ^c) (2*i+1) (2*i+1-j) := by
  have hjs : j*c ≤ s := by rw [q.center];exact Nat.mul_le_mul_right c hj
  have := q.lo
  have := q.ord
  have := q.hi
  have := q.late
  have hb := residual k q (j*c) hjs
  have hbad : τ^(j*c)*(τ^(2*s+c-2*(j*c))-τ^(u-j*c)*(τ^(b-j*c)+τ^(d-j*c))) = 0 := by
    rw [hb.2,mul_neg (τ^(j*c)) (τ^(u+d-2*(j*c))),←pow_add,t_power_zero k (by omega),neg_zero]
  have r := both_models (R:=J) (p:=τ^(j*c)) (X:=τ^(u-j*c)) (Y:=τ^(b-j*c)) (Z:=τ^(2*s+c-2*(j*c))) (W:=τ^(b-j*c)+τ^(d-j*c)) (show τ^(j*c)*(τ^(2*s+c-2*(j*c))-τ^(u-j*c)*τ^(b-j*c))=0
    by rw [hb.1,mul_zero]) hbad
  rw [mul_add,←pow_add,←pow_add,←pow_add,←pow_add,show j*c+(u-j*c)=u by omega,
    show j*c+(b-j*c)=b by omega,show j*c+(d-j*c)=d by omega] at r
  have hz : (τ^c)^(2*i+1-j)=τ^(j*c+(2*s+c-2*(j*c))) := by
    rw [←pow_mul,mul_comm c, Nat.sub_mul,add_mul,one_mul,mul_assoc,←q.center]
    congr 1
    omega
  unfold agree
  rw [show 2*i+1-(2*i+1-j)=j by omega,hz,←pow_mul,mul_comm c j]
  exact r

include q in
theorem all_ideals (j : ℕ) (hj : j ≤ 2*i+1) :
    agree (τ^u) (τ^b) (τ^b+τ^d) (τ^c) (2*i+1) j := by
  by_cases h : j ≤ i
  · exact (complementary k q j h).1
  · have e := (complementary k q (2*i+1-j) (by omega)).2
    rwa [show 2*i+1-(2*i+1-j)=j by omega] at e

end OddSeries419
