import EvenPublic419

namespace EvenSample419
open OddJetOrders419 EvenCut419 EvenVisible419 EvenPrecision419 EvenOrder419
universe u
variable (k : Type u) [Field k]
local notation "T" => (PowerSeries.X : PowerSeries k)
local notation "π" => cut k 7
local notation "S" => PowerSeries k

noncomputable def unitSeries : S := 1+T
local notation "U" => unitSeries k
noncomputable def A (a : ℕ) := T^a*U
noncomputable def Z := T^2*U
noncomputable def Bgood (b : ℕ) := T^b*U^3
noncomputable def Bbad (b : ℕ) := T^b*(U^3-T)

theorem order {a : ℕ} (ha : a<7) {w : S} (hw : PowerSeries.constantCoeff k w=1) :
    Visible (π (T^a*w)) a := by
  have hu : IsUnit w := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hw];exact isUnit_one)
  obtain ⟨u,h⟩ := hu.map π
  apply visible_unit ha u
  rw [map_mul,map_pow,cut_X,h]

theorem residual {a b : ℕ} (bal : a+b=8) :
    A k a*Bgood k b=(Z k)^4 ∧ A k a*Bbad k b-(Z k)^4=T^9*(-U) := by
  have eq : A k a*Bgood k b=(Z k)^4 := by
    unfold A Bgood Z
    rw [mul_mul_mul_comm,←pow_add,bal];ring
  refine ⟨eq,?_⟩
  rw [←eq,A,Bbad,Bgood,mul_mul_mul_comm,mul_mul_mul_comm (T^a) U (T^b) (U^3),←pow_add,bal]
  ring

theorem strict (a b : ℕ) (ha : 3≤a) (hb : 3≤b) (bal : a+b=8) :
    Profile (π (A k a)) (π (Bbad k b)) (π (Z k)) 2 (min a b) 2 ∧
    Profile (π (A k a)) (π (Bgood k b)) (π (Z k)) 2 (min a b) (min a b) := by
  have hx : Visible (π (A k a)) a := order k (by omega) (by simp [unitSeries])
  have hy : Visible (π (Bbad k b)) b := order k (by omega) (by simp [unitSeries])
  have hf : Visible (π (Bgood k b)) b := order k (by omega) (by simp [unitSeries])
  have hz : Visible (π (Z k)) 2 := order k (by decide) (by simp [unitSeries])
  obtain ⟨g,f⟩ := residual k bal
  have jet : π (A k a)*π (Bbad k b)=π (Z k)^(2*2) := by
    rw [←map_pow,←map_mul,cut_eq,show 2*2=4 by rfl,f]
    exact dvd_mul_of_dvd_left (pow_dvd_pow T (by decide : 7≤9)) _
  have full : π (A k a)*π (Bgood k b)=π (Z k)^(2*2) := by
    rw [←map_pow,←map_mul,g]
  obtain ⟨e,h,_⟩ := balanced (by decide : 0 < 2) hx hy hz bal jet
  obtain ⟨d,p,_⟩ := balanced (by decide : 0 < 2) hx hf hz bal full
  have et := h.2.2.2.2 (A k a) (Bbad k b) (Z k) rfl rfl rfl
  have lo : 2≤e := (et 2 (by omega)).mp (by
    change T^9 ∣ A k a*Bbad k b-(Z k)^4
    rw [f];exact dvd_mul_right _ _)
  have hi : ¬3≤e := by
    intro s
    have hh := (et 3 (by omega)).mpr s
    change T^(9+1) ∣ A k a*Bbad k b-(Z k)^4 at hh
    rw [f,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ PowerSeries.X_ne_zero),
      PowerSeries.X_dvd_iff] at hh
    simp [unitSeries] at hh
  have dg : d=min a b := p.2.2.1.mp ⟨A k a,Bgood k b,Z k,rfl,rfl,rfl,g⟩
  rw [show e=2 by omega] at h
  rw [dg] at p
  exact ⟨h,p⟩

def Control (a b : ℕ) :=
  let x := π (A k a)
  let y := π (Bbad k b)
  let y' := π (Bgood k b)
  let z := π (Z k)
  middle x y z 2 2 ∧ ¬middle x y z 2 1 ∧ Lifts x y z 2 9 ∧ ¬Lifts x y z 2 10 ∧
  ¬Formal x y z 2 ∧ Formal x y' z 2 ∧ ¬middle x y' z 2 2

theorem control (a b : ℕ) (ha : 3≤a) (hb : 3≤b) (bal : a+b=8) : Control k a b := by
  obtain ⟨f,g⟩ := strict k a b ha hb bal
  exact ⟨(f.2.1 _).mpr le_rfl,fun h => (by decide : ¬2≤1) ((f.2.1 _).mp h),
    (f.2.2.2.1 _).mpr (Or.inr le_rfl),fun h => by have := (f.2.2.2.1 _).mp h;omega,
    fun h => by have := f.2.2.1.mp h;omega,g.2.2.1.mpr rfl,fun h => by
      have := (g.2.1 _).mp h;omega⟩

theorem both_and_tie : Control k 3 5 ∧ Control k 5 3 ∧ Control k 4 4 :=
  ⟨control k _ _ (by decide) (by decide) rfl,control k _ _ (by decide) (by decide) rfl,
    control k _ _ (by decide) (by decide) rfl⟩

#print axioms both_and_tie
#print axioms residual
#print axioms strict
end EvenSample419

