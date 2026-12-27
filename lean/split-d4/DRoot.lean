import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-! Valuations and square-root correction extracted from DJet. -/
namespace DJet
noncomputable section
open PowerSeries
section
variable {k : Type*} [Field k]

/-- In the recursion at n+1 the unknown appears only in the two end terms. -/
def rootCoeff (f : k⟦X⟧) (r : k) : ℕ → k
  | 0 => r
  | n+1 =>
    (coeff k (n+1) f - ∑ i ∈ Finset.range n, if _h : i < n then
      rootCoeff f r (i+1) * rootCoeff f r (n-i) else 0) / (r+r)
termination_by m => m
decreasing_by all_goals omega

theorem root_series [NeZero (2:k)] (f : k⟦X⟧) {r : k} (hr : r ≠ 0)
    (hc : r^2 = constantCoeff k f) :
    ∃ g : k⟦X⟧, constantCoeff k g = r ∧ g^2 = f := by
  have hr' : r+r ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (NeZero.ne _) hr
  refine ⟨mk (rootCoeff f r),by rw [constantCoeff_mk,rootCoeff],?_⟩
  apply PowerSeries.ext
  intro n
  rw [sq,coeff_mul]
  simp only [coeff_mk]
  cases n with
  | zero => simp [rootCoeff,← sq,coeff_zero_eq_constantCoeff_apply,hc]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_self, Nat.sub_zero, Nat.zero_add,
      Nat.succ_eq_add_one]
    rw [show rootCoeff f r 0 = r by rw [rootCoeff]]
    let m := ∑ i ∈ Finset.range n, rootCoeff f r (i+1) * rootCoeff f r (n-i)
    have h : rootCoeff f r (n+1) = (coeff k (n+1) f - m)/(r+r) := by
      rw [rootCoeff]
      congr 2
      exact Finset.sum_congr rfl fun i hi => dif_pos (Finset.mem_range.mp hi)
    change m + r * rootCoeff f r (n+1) + rootCoeff f r (n+1) * r = _
    rw [h]
    calc
      _ = m + ((coeff k (n+1) f - m)/(r+r)) * (r+r) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hr',add_sub_cancel]

theorem drop_unit {a b c : k⟦X⟧} (u : IsUnit c) (h : a ∣ b*c) : a ∣ b := by
  obtain ⟨d,hd⟩ := u.dvd (a:=1)
  simpa only [mul_assoc,← hd,mul_one] using dvd_mul_of_dvd_left h d

theorem correct [NeZero (2:k)] {x g : k⟦X⟧} {a N : ℕ} (lt : a < N)
    (u : k⟦X⟧) (hu : IsUnit u) (hx : x = X^a*u)
    (near : X^(N+a) ∣ x^2+g) : ∃ y : k⟦X⟧, X^N ∣ y-x ∧ y^2+g=0 := by
  obtain ⟨d,hd⟩ := near
  let v := u^2 - X^(N-a)*d
  have hv : constantCoeff k u ^ 2 = constantCoeff k v := by
    simp [v,map_pow,zero_pow (Nat.sub_ne_zero_of_lt lt)]
  have non := isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp hu)
  obtain ⟨w,hw,he⟩ := root_series v non hv
  have unit : IsUnit (w+u) := by
    rw [isUnit_iff_constantCoeff,map_add,hw,isUnit_iff_ne_zero,← two_mul]
    exact mul_ne_zero (NeZero.ne _) non
  have sub : X^(N-a) ∣ w-u := by
    apply drop_unit unit
    rw [show (w-u)*(w+u)=w^2-u^2 by ring,he]
    exact ⟨-d,by unfold v; ring⟩
  refine ⟨X^a*w,?_,?_⟩
  · rw [hx,← mul_sub]
    have h := mul_dvd_mul_left ((X : k⟦X⟧)^a) sub
    rwa [← pow_add,Nat.add_sub_of_le lt.le] at h
  · have hp : (X : k⟦X⟧)^a * X^a * X^(N-a) = X^(N+a) := by
      rw [← pow_add,← pow_add,show a+a+(N-a)=N+a by omega]
    rw [hx,← hp] at hd
    rw [mul_pow,he]
    unfold v
    calc
      _ = (X^a*u)^2+g - X^a*X^a*X^(N-a)*d := by ring
      _ = 0 := by rw [hd,sub_self]
end

section
variable {k : Type*} [Field k]

def Val (x : k⟦X⟧) (a : ℕ) : Prop := ∃ u : k⟦X⟧, IsUnit u ∧ x=X^a*u

theorem finite_val {x : k⟦X⟧} (h : x ≠ 0) : ∃ a, Val x a :=
  ⟨x.order.toNat, x.Unit_of_divided_by_X_pow_order, Units.isUnit _,
    by rw [Unit_of_divided_by_X_pow_order_nonzero h,X_pow_order_mul_divXPowOrder]⟩

theorem Val.power (a : ℕ) : Val ((X:k⟦X⟧)^a) a := ⟨1,isUnit_one,by rw [mul_one]⟩

variable {a b N : ℕ} {f g : k⟦X⟧}

theorem Val.mul (hf : Val f a) (hg : Val g b) : Val (f*g) (a+b) := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  exact ⟨u*v,hu.mul hv,by rw [pow_add]; ring⟩

theorem Val.neg (hf : Val f a) : Val (-f) a := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨-u,hu.neg,by ring⟩

theorem Val.dvd (hf : Val f a) : X^N ∣ f ↔ N ≤ a := by
  obtain ⟨u,hu,rfl⟩ := hf
  constructor
  · intro h
    by_contra hn
    have s : (X:k⟦X⟧)^a * X ∣ X^a*u := by
      rw [← pow_succ]
      exact dvd_trans (pow_dvd_pow _ (Nat.succ_le_of_lt (lt_of_not_ge hn))) h
    exact X_prime.not_dvd_one (dvd_trans
      ((mul_dvd_mul_iff_left (pow_ne_zero a X_ne_zero)).mp s) hu.dvd)
  · exact fun l => dvd_mul_of_dvd_left (pow_dvd_pow _ l) _

theorem Val.unique (hf : Val f a) (hg : Val f b) : a=b :=
  le_antisymm (hg.dvd.mp (hf.dvd.mpr le_rfl)) (hf.dvd.mp (hg.dvd.mpr le_rfl))

theorem truncated (h : ¬ X^N ∣ f) : ∃ a < N, Val f a := by
  obtain ⟨i,e⟩ := finite_val (show f ≠ 0 from fun h0 => h (by rw [h0]; exact dvd_zero _))
  exact ⟨i,lt_of_not_ge (mt e.dvd.mpr h),e⟩

theorem Val.close (hf : Val f a) (l : a < N) (hg : X^N ∣ g-f) : Val g a := by
  have t : ¬ X^N ∣ f := mt hf.dvd.mp (not_le.mpr l)
  have ng : ¬ X^N ∣ g := fun e => t (by simpa using dvd_sub e hg)
  obtain ⟨b,lb,q⟩ := truncated ng
  have ab : a ≤ b := q.dvd.mp (by
    simpa using dvd_add (dvd_trans (pow_dvd_pow _ l.le) hg) (hf.dvd.mpr le_rfl))
  have ba : b ≤ a := hf.dvd.mp (by
    simpa using dvd_sub (q.dvd.mpr le_rfl) (dvd_trans (pow_dvd_pow _ lb.le) hg))
  rwa [le_antisymm ab ba]

theorem square_order {x : k⟦X⟧} (hf : Val f a) (eq : x^2+f=0) : ∃ b, a=b+b ∧ Val x b := by
  have hn : x ≠ 0 := by
    intro e
    have h0 : f = 0 := by simpa [e] using eq
    exact (Nat.not_succ_le_self a) (hf.dvd.mp (by rw [h0]; exact dvd_zero _))
  obtain ⟨b,hb⟩ := finite_val hn
  refine ⟨b,hf.neg.unique ?_,hb⟩
  rw [← eq_neg_of_add_eq_zero_left eq,sq]
  exact hb.mul hb
end
end
end DJet
#print axioms DJet.root_series
#print axioms DJet.drop_unit
#print axioms DJet.correct
#print axioms DJet.finite_val
#print axioms DJet.Val.power
#print axioms DJet.Val.mul
#print axioms DJet.Val.neg
#print axioms DJet.Val.dvd
#print axioms DJet.Val.unique
#print axioms DJet.truncated
#print axioms DJet.Val.close
#print axioms DJet.square_order
