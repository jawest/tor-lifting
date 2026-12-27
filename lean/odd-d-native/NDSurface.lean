import NDObjects
namespace OddDerived
open DFour DFour.Odd DFour.Odd.Vis DFour.Orders AToricPeriodicExact419
noncomputable section
set_option maxHeartbeats 800000
variable (k : Type) [Field k] (m : ℕ)
def equation := rel (Xc k) (Xc k) (Zc k) ((Yc k)^2-Zc k*((Zc k)^m)^2)
abbrev Surf := Q (equation k m)
def restrict : S k →+* Surf k m := Ideal.Quotient.mk _
def xx := restrict k m (Xc k)
def yy := restrict k m (Yc k)
def zz := restrict k m (Zc k)
def uu := restrict k m ((Zc k)^m)

theorem coef {R B : Type} [CommRing R] [CommRing B] (p : R →+* B) (x y z : R) (j : ℕ) :
    p (rel x x z (y^2-z*(z^j)^2))=(p x)^2-p z*((p y)^2-p z*(p z^j)^2) := by
  simp only [rel,map_sub,map_mul,map_pow,←sq]

theorem equation_ne : equation k m≠0 := by
  intro e
  let B := Polynomial (Polynomial k)
  have h (t : B) : t^2 - (Polynomial.C (Polynomial.X : Polynomial k)) *
      ((Polynomial.X : B)^2 - Polynomial.C (Polynomial.X : Polynomial k) *
        (Polynomial.C (Polynomial.X : Polynomial k)^m)^2) = 0 := by
    have h := congrArg (Polynomial.evalRingHom t) e
    have p := (coef (Polynomial.evalRingHom t) (Xc k) (Yc k) (Zc k) m).symm.trans
      (h.trans (map_zero _))
    have ex : Polynomial.evalRingHom t (Xc k) = t := Polynomial.eval_X
    have ey : Polynomial.evalRingHom t (Yc k) = Polynomial.X := Polynomial.eval_C
    have ez : Polynomial.evalRingHom t (Zc k) = Polynomial.C Polynomial.X := Polynomial.eval_C
    rw [ex,ey,ez] at p
    exact p
  have z := h 0
  rw [zero_pow (by decide : 2≠0),zero_sub,neg_eq_zero] at z
  have w := h 1
  rw [one_pow,z,sub_zero] at w
  exact one_ne_zero w

theorem valid : Good (xx k m) (yy k m) (zz k m) (uu k m) :=
  good (Xc k) (Yc k) (Zc k) (Zc k^m) (equation_ne k m) (cone_hyp k 1 1).2.1
    (by simpa only [pow_one] using (cone_hyp k 1 1).2.2)

variable {k m} {B : Type} [CommRing B]
def eval (σ : k →+* B) (x y z : B) : S k →+* B :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom σ z) y) x

theorem kill_ideal {A : Type} [CommRing A] (ψ : A →+* B) (g : A) (hg : ψ g=0) :
    ∀ t ∈ Ideal.span {g}, ψ t=0 := by
  intro t ht
  obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp ht
  rw [map_mul,hg,zero_mul]

def descend {A : Type} [CommRing A] (ψ : A →+* B) (g : A) (hg : ψ g=0) :
    Q g →+* B :=
  Ideal.Quotient.lift _ ψ (kill_ideal ψ g hg)

theorem exists_eval {A : Type} [CommRing A] (ψ : A →+* B) (g : A) (hg : ψ g=0) :
    ∃ φ : Q g →+* B, ∀ t, φ (Ideal.Quotient.mk (Ideal.span {g}) t)=ψ t :=
  ⟨descend ψ g hg,fun _ => rfl⟩

theorem specialize (σ : k →+* B) {x y z : B} (j : x^2-z*(y^2-z*(z^m)^2)=0) :
    ∃ ρ : Surf k m →+* B, ρ (xx k m)=x ∧ ρ (yy k m)=y ∧
      ρ (zz k m)=z ∧ ρ (uu k m)=z^m := by
  let ψ := eval σ x y z
  have ex : ψ (Xc k)=x := by simp [ψ,eval,Xc]
  have ey : ψ (Yc k)=y := by simp [ψ,eval,Yc]
  have ez : ψ (Zc k)=z := by simp [ψ,eval,Zc]
  have he : ψ (equation k m)=0 := by
    refine (coef ψ (Xc k) (Yc k) (Zc k) m).trans ?_
    rw [ex,ey,ez];exact j
  obtain ⟨φ,hφ⟩ := exists_eval (A:=S k) (B:=B) ψ (equation k m) he
  have hq : ψ (Zc k^m) = z^m := by rw [map_pow,ez]
  exact ⟨φ,(hφ _).trans ex,(hφ _).trans ey,(hφ _).trans ez,(hφ _).trans hq⟩

open PowerSeries
theorem jet {x y z : k⟦X⟧} {n : ℕ} (h : X^n ∣ F (m+m+1) x y z) :
    ∃ ρ : Surf k m →+* ModT k n, ρ (xx k m)=cut n x ∧ ρ (yy k m)=cut n y ∧
      ρ (zz k m)=cut n z ∧ ρ (uu k m)=cut n (z^m) := by
  rw [translate,←null_iff] at h
  simp only [map_sub,map_pow,map_mul] at h
  rw [map_pow]
  exact specialize ((cut n).comp (C k)) h
end
end OddDerived
