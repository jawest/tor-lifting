import ShiftQuotient
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders Shift
variable {K : Type*} [Field K] {n j : ℕ}
    {M : Type*} [AddCommGroup M] [Module K⟦X⟧ M]
    {P : Type*} [AddCommGroup P] [Module (ModT K n) P]

structure Reduction (K : Type*) [Field K] (n : ℕ)
    (M : Type*) [AddCommGroup M] [Module K⟦X⟧ M]
    (P : Type*) [AddCommGroup P] [Module (ModT K n) P] where
  red : M → P
  onto : Function.Surjective red
  ker : ∀ v, red v=0 ↔ ∃ w, v=(X:K⟦X⟧)^n • w
  smul : ∀ c : K⟦X⟧, ∀ v, red (c • v)=cut n c • red v

def base (K : Type*) [Field K] (n : ℕ) : Reduction K n K⟦X⟧ (ModT K n) where
  red := cut n
  onto := Ideal.Quotient.mk_surjective
  ker v := null_iff v
  smul := map_mul _

def twice (p : Reduction K n M P) : Reduction K n (M × M) (P × P) where
  red v := (p.red v.1,p.red v.2)
  onto := by
    rintro ⟨x,y⟩
    obtain ⟨v,rfl⟩ := p.onto x
    obtain ⟨w,rfl⟩ := p.onto y
    exact ⟨(v,w),rfl⟩
  ker := by
    rintro ⟨v,w⟩
    change (p.red v,p.red w)=(0,0) ↔ _
    rw [Prod.mk.injEq,p.ker,p.ker]
    exact ⟨fun ⟨⟨x,hx⟩,⟨y,hy⟩⟩ => ⟨(x,y),Prod.ext hx hy⟩,
      fun ⟨z,hz⟩ => ⟨⟨z.1,congrArg Prod.fst hz⟩,⟨z.2,congrArg Prod.snd hz⟩⟩⟩
  smul c v := Prod.ext (p.smul c _) (p.smul c _)

def Small {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (D E : V →ₗ[R] V) (t : R) := ∀ v, D v=0 → ∃ w, E w=t • v

theorem iteration {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (t : R) (E : V →ₗ[R] V) (step : ∀ v, ∃ w, E v=t • E w)
    (i : ℕ) (v : V) : ∃ w, E v=t^i • E w := by
  induction i generalizing v with
  | zero => exact ⟨v,by simp⟩
  | succ i ih =>
    obtain ⟨u,hu⟩ := step v
    obtain ⟨w,hw⟩ := ih u
    exact ⟨w,by rw [hu,hw,pow_succ',mul_smul]⟩

variable [NoZeroSMulDivisors K⟦X⟧ M]

theorem width (p : Reduction K n M P)
    (D E : M →ₗ[K⟦X⟧] M) (d e : P →ₗ[ModT K n] P)
    (hD : ∀ v, p.red (D v)=d (p.red v)) (hE : ∀ v, p.red (E v)=e (p.red v))
    {f : K⟦X⟧} (fac : ∀ v, D (E v)=f • v ∧ E (D v)=f • v)
    (jet : X^n ∣ f) (nz : ∃ u, e u≠0)
    (dep : ∀ v, ∃ w, E v=(X:K⟦X⟧)^(j+1) • w) :
    ¬Small d e (cut n (X^j)) ↔ X^(n+(j+1)) ∣ f := by
  classical
  obtain ⟨g,hg⟩ := jet
  rw [pow_add,hg,mul_dvd_mul_iff_left (pow_ne_zero n X_ne_zero)]
  constructor
  · intro long
    by_contra bad
    obtain ⟨b,hb,U,u,eq⟩ := DJet.truncated bad
    have dv : g ∣ X^j := (scale (show DJet.Val g b from ⟨U,u,eq⟩) _).mpr
      (pow_dvd_pow _ (by omega))
    obtain ⟨r,hr⟩ := dv
    apply long
    intro x hx
    obtain ⟨v,rfl⟩ := p.onto x
    obtain ⟨w,hw⟩ := (p.ker (D v)).mp ((hD _).trans hx)
    have e1 := (fac v).2
    rw [hw,map_smul,hg,mul_smul] at e1
    have e2 := smul_right_injective M (pow_ne_zero n (X_ne_zero (R:=K))) e1
    exact ⟨p.red (r • w),by rw [←hE,map_smul,e2,←mul_smul,mul_comm r,←hr,p.smul]⟩
  rintro ⟨r,h⟩ sh
  have step (x : P) : ∃ w, e x=cut (k:=K) n X • e w := by
    obtain ⟨v,rfl⟩ := p.onto x
    obtain ⟨u,hu⟩ := dep v
    have e1 := (fac v).1
    rw [hu,map_smul,hg,h,mul_left_comm,mul_smul] at e1
    have e2 := smul_right_injective M (pow_ne_zero (j+1) (X_ne_zero (R:=K))) e1
    have cy : d (p.red u)=0 := by
      rw [←hD,p.ker]
      exact ⟨r • v,by rw [e2,mul_smul]⟩
    obtain ⟨w,hw⟩ := sh _ cy
    exact ⟨w,by rw [←hE,hu,p.smul,pow_succ',map_mul,mul_smul,hw]⟩
  obtain ⟨v,hv⟩ := nz
  obtain ⟨w,hw⟩ := iteration _ _ step n v
  exact hv (by rw [hw,←map_pow,(null_iff _).mpr dvd_rfl];exact zero_smul (ModT K n) (e w))
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.iteration
#print axioms DFour.Odd.Vis.width
