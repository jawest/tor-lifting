import NDDiagram
namespace OddDerived
noncomputable section
open PowerSeries DFour DFour.Orders DFour.Odd DFour.Odd.Vis DFour.Odd.Shift
variable {B : Type} [CommRing B]

theorem invisible_nonzero {z : B} (hz : z≠0) (sqz : z*z=0) :
    fh 0 0 z z ≠ 0 ∧ gh 0 0 z z ≠ 0 ∧ th 0 0 z z ≠ 0 := by
  have de (v : Four B) : md 0 0 z z v=0 ∧ me 0 0 z z v=0 := by
    constructor <;> ext <;> simp [md,me,dm,sqz]
  let v : Cy 0 z (0^2-z*z^2) := ⟨(z,0),by
    change d 0 z (0^2-z*z^2) (z,0) = 0
    ext <;> simp [d,mat,sqz]⟩
  let w : mcy 0 0 z z := ⟨((1,0),(0,0)),(de _).1⟩
  have notbd {q : mcy 0 0 z z} (h : (mbd 0 0 z z).mkQ q=0) : q.val=0 := by
    obtain ⟨p,hp⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact hp.symm.trans (de _).2
  refine ⟨?_,?_,?_⟩
  · intro h
    have e : (mbd 0 0 z z).mkQ (fcy 0 0 z z v)=0 := by
      change fh 0 0 z z ((Bd 0 z (0^2-z*z^2)).mkQ v)=0
      rw [h,LinearMap.zero_apply]
    have c : rawF 0 z (z,0)=0 := notbd e
    exact hz (neg_eq_zero.mp (congrArg (fun a : Four B => a.2.1) c))
  · intro h
    have e : (Bd 0 z (0^2-z*z^2)).mkQ (gcy 0 0 z z w)=0 := by
      change gh 0 0 z z ((mbd 0 0 z z).mkQ w)=0
      rw [h,LinearMap.zero_apply]
    obtain ⟨q,hq⟩ := (Submodule.Quotient.mk_eq_zero _).mp e
    have c : z*q.1= -1 := by simpa [DFour.e,mat,gcy,w,backward,rawG] using congrArg Prod.snd hq
    have a := congrArg (fun x => z*x) c
    exact hz (by simpa [←mul_assoc,sqz] using a)
  intro h
  have e : (mbd 0 0 z z).mkQ (tcy 0 0 z z w)=0 := by
    change th 0 0 z z ((mbd 0 0 z z).mkQ w)=0
    rw [h,LinearMap.zero_apply]
  have c : rawT z ((1,0),(0,0))=0 := notbd e
  have q : (-1:B)=0 := congrArg (fun a : Four B => a.2.1) c
  exact hz (by simpa using congrArg (fun x => z*x) q)

theorem loop_nonzero (D : Diagram B) {l q t : B}
    (h : Route D.f D.t D.g l q 1) (hn : ¬Route D.f D.t D.g l q t) :
    D.f≠0 ∧ D.g≠0 ∧ D.t≠0 := by
  refine ⟨?_,?_,?_⟩
  · intro he
    apply hn
    intro v
    exact ⟨0,0,0,by simp [he]⟩
  · intro he
    apply hn
    intro v
    obtain ⟨p,r,_,hp,hr,_⟩ := h v
    exact ⟨p,r,0,hp,hr,by simp [he]⟩
  intro he
  apply hn
  intro v
  obtain ⟨p,_,_,hp,_⟩ := h v
  exact ⟨p,0,0,hp,by simp [he]⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : NeZero (2:ZMod 5) := ⟨by decide⟩

theorem first_window (v : F5) :
    Signal 10 4 2 0 (X^9) (Y5 v) (X^4) (X^4) := by
  have u : IsUnit (1+C F5 v*X^2 : S5) := by rw [isUnit_iff_constantCoeff];simp
  have eq : X^10 ∣ Odd.F 3 (X^9) (Y5 v) (X^4) := by
    rw [Odd.F]
    apply dvd_sub
    · rw [←pow_mul];exact pow_dvd_pow _ (by decide)
    apply dvd_trans (pow_dvd_pow _ (by decide : 10≤4+12))
    rw [pow_add];apply mul_dvd_mul (dvd_refl _)
    unfold Y5
    rw [mul_pow,←pow_mul,←pow_mul]
    exact dvd_sub (dvd_mul_right _ _) dvd_rfl
  have st := (basic (m:=1) (DJet.Val.power 9) (by decide : 9<10)
    (a:=4) (b:=6) ⟨by decide,dvd_refl _,fun _ => DJet.Val.power _⟩
    ⟨by decide,dvd_mul_right _ _,fun _ => ⟨_,u,rfl⟩⟩ eq
    (by decide : 8≤depth 3 9 4 6) (by decide)).mp (by simpa using (d5 v).1)
  rw [translate 1,pow_one] at st
  exact (window (A:=(1:S5)) (a:=1) isUnit_one u (by decide : 4+2+2+2=10)
    (by decide) (by decide : 0≤2) (by decide) (W:=X) (by simp)
    (by ring : (X:S5)^9 = X^4*(X^2)^2*X)
    (by unfold Y5;ring : Y5 v=X^4*X^2*(1+C F5 v*X^2))
    (by ring : (X:S5)^4=(X^2)^2*1)
    (by ring : (X:S5)^4=X^4*1) st).mpr st
end
end OddDerived
