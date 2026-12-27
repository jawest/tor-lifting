import NDRead
import NDNonzero
import NDDepth
namespace OddDerived
noncomputable section
open PowerSeries DFour DFour.Orders DFour.Odd DFour.Odd.Vis
set_option maxHeartbeats 800000
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : NeZero (2:ZMod 5) := ⟨by decide⟩

def Live {B : Type} [CommRing B] (D : Diagram B) := D.f≠0 ∧ D.g≠0 ∧ D.t≠0

theorem invisible :
    ∃ ρ : Surf F5 1 →+* ModT F5 3,
      Eval ρ 0 0 (X^2) ∧ Live (evaluated ρ) := by
  have e : X^3 ∣ Odd.F 3 (0:S5) 0 (X^2) := by
    rw [show Odd.F 3 (0:S5) 0 (X^2)=X^8 by rw [Odd.F];ring]
    exact pow_dvd_pow _ (by decide)
  obtain ⟨ρ,h⟩ := jet (m:=1) e
  have mt := comparison ρ h
  rw [map_zero,pow_one (X^2 : S5)] at mt
  have nz : cut 3 ((X:S5)^2) ≠ 0 := by
    rw [Ne,null_iff,(DJet.Val.power 2).dvd]
    decide
  have sqz : cut 3 ((X:S5)^2)*cut 3 ((X:S5)^2)=0 := by
    rw [←map_mul,←pow_add,null_iff];exact pow_dvd_pow _ (by decide)
  obtain ⟨a,b,c⟩ := mt.nonzero
  unfold Live
  exact ⟨ρ,h,by rw [a,b,c];exact invisible_nonzero nz sqz⟩

def Digit (ρ : Surf F5 1 →+* ModT F5 10) (i : ℕ) :=
  let D := evaluated ρ
  let t := cut 10 (X:S5)
  Route D.f D.t D.g (t^4) (t^2) (t^i)

theorem reg (v : F5) :
    ∃ ρ : Surf F5 1 →+* ModT F5 10, Eval ρ (X^9) (Y5 v) (X^4) ∧
      Digit ρ 0 ∧ (Digit ρ 1 ↔ 1-2*v=0) ∧ (¬Digit ρ 1 → Live (evaluated ρ)) := by
  have t : X^18 ∣ Odd.F 3 (X^9) (Y5 v) (X^4) :=
    ⟨1-2*C F5 v-C F5 v^2*X^2,by rw [Odd.F];unfold Y5;ring⟩
  obtain ⟨ρ,h⟩ := jet (m:=1) (dvd_trans (pow_dvd_pow _ (by decide : 10≤18)) t)
  have mt := comparison ρ h
  rw [pow_one (X^4 : S5)] at mt
  have eq (i : ℕ) : Digit ρ i ↔ Signal 10 4 2 i (X^9) (Y5 v) (X^4) (X^4) :=
    mt.route _ _ _ _
  have h0 := (eq 0).mpr (first_window v)
  refine ⟨ρ,h,h0,(eq 1).trans (d5 v).2.2.1,?_⟩
  intro h1
  unfold Digit at h0
  dsimp only [pow_zero] at h0
  exact loop_nonzero _ h0 h1

theorem signed :
    ∃ ρ σ : Surf F5 1 →+* ModT F5 10,
      Eval ρ (X^9) (Y5 3) (X^4) ∧ Eval σ (X^9) (Y5 1) (X^4) ∧
      Digit ρ 1 ∧ ¬Digit σ 1 ∧ Live (evaluated σ) ∧
      Arc 3 10 (X^9) (Y5 3) (X^4) ∧ At 3 10 18 (X^9) (Y5 1) (X^4) ∧
      ¬At 3 10 19 (X^9) (Y5 1) (X^4) := by
  obtain ⟨ρ,he,_,ha,_⟩ := reg 3
  obtain ⟨σ,hs,_,hb,hb'⟩ := reg 1
  have hn : ¬ Digit σ 1 := by rw [hb];decide
  exact ⟨ρ,σ,he,hs,ha.mpr (by decide),hn,hb' hn,deep_pair.2.1,(d5 1).2.1,deep_pair.2.2.2⟩
end
end OddDerived
