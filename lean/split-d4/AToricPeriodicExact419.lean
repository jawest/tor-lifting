import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination

namespace AToricPeriodicExact419

abbrev Q {S : Type*} [CommRing S] (f : S) := S ⧸ Ideal.span {f}

section General
variable {S : Type*} [CommRing S] [IsDomain S]
variable (x y a b : S)

def rel := x*y-a*b
local notation "F" => rel x y a b
local notation "π" => Ideal.Quotient.mk (Ideal.span {F})

def lower (p : Q F × Q F) : Q F × Q F :=
  (-π a * p.1 - π y * p.2, π x * p.1 + π b * p.2)
def upper (p : Q F × Q F) : Q F × Q F :=
  (π b * p.1 + π y * p.2, -π x * p.1 - π a * p.2)
def aug (p : Q F × Q F) : Q F := π x * p.1 + π a * p.2

omit [IsDomain S] in
private theorem kernel_iff (r : S) : π r = 0 ↔ ∃ q, r = F*q := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rfl

omit [IsDomain S] in
private theorem rel_image : π x * π y = π a * π b := by
  have e := (kernel_iff x y a b F).mpr ⟨1, by ring⟩
  apply sub_eq_zero.mp
  simpa [rel] using e

theorem lower_exact (hf : F ≠ 0) (p : Q F × Q F) :
    lower x y a b p = (0,0) ↔ ∃ q, upper x y a b q = p := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective p.1
    obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective p.2
    have e : π (-a*u-y*v) = 0 := by
      simpa [hu,hv,lower] using congrArg Prod.fst h
    have e' : π (x*u+b*v) = 0 := by
      simpa [hu,hv,lower] using congrArg Prod.snd h
    obtain ⟨s,hs⟩ := (kernel_iff x y a b _).mp e
    obtain ⟨t,ht⟩ := (kernel_iff x y a b _).mp e'
    have e1 : F*u = F*(b*s+y*t) := by
      unfold rel at *
      linear_combination b*hs+y*ht
    have e2 : F*v = F*(-x*s-a*t) := by
      unfold rel at *
      linear_combination -x*hs-a*ht
    use (π s,π t)
    apply Prod.ext
    · simpa [upper,hu] using (congrArg π (mul_left_cancel₀ hf e1)).symm
    · simpa [upper,hv] using (congrArg π (mul_left_cancel₀ hf e2)).symm
  · rintro ⟨q,rfl⟩
    have h := rel_image x y a b
    apply Prod.ext <;> simp [lower,upper]
    · linear_combination q.1*h
    · linear_combination q.2*h

theorem upper_exact (hf : F ≠ 0) (p : Q F × Q F) :
    upper x y a b p = (0,0) ↔ ∃ q, lower x y a b q = p := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective p.1
    obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective p.2
    have e : π (b*u+y*v) = 0 := by
      simpa [hu,hv,upper] using congrArg Prod.fst h
    have e' : π (-x*u-a*v) = 0 := by
      simpa [hu,hv,upper] using congrArg Prod.snd h
    obtain ⟨s,hs⟩ := (kernel_iff x y a b _).mp e
    obtain ⟨t,ht⟩ := (kernel_iff x y a b _).mp e'
    have e1 : F*u = F*(-a*s-y*t) := by
      unfold rel at *
      linear_combination -a*hs-y*ht
    have e2 : F*v = F*(x*s+b*t) := by
      unfold rel at *
      linear_combination x*hs+b*ht
    use (π s,π t)
    apply Prod.ext
    · simpa [lower,hu] using (congrArg π (mul_left_cancel₀ hf e1)).symm
    · simpa [lower,hv] using (congrArg π (mul_left_cancel₀ hf e2)).symm
  · rintro ⟨q,rfl⟩
    have h := rel_image x y a b
    apply Prod.ext <;> simp [lower,upper]
    · linear_combination q.1*h
    · linear_combination q.2*h

theorem aug_exact (hx : Prime x) (ha : ¬ x ∣ a) (p : Q F × Q F) :
    aug x y a b p = 0 ↔ ∃ q, lower x y a b q = p := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective p.1
    obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective p.2
    have e : π (x*u+a*v) = 0 := by simpa [aug,hu,hv] using h
    obtain ⟨w,hw⟩ := (kernel_iff x y a b _).mp e
    have e1 : a*(v+b*w) = x*(y*w-u) := by
      unfold rel at *
      linear_combination hw
    have d : x ∣ a*(v+b*w) := ⟨y*w-u,e1⟩
    obtain ⟨s,hs⟩ := (hx.dvd_mul.mp d).resolve_left ha
    have e2 : x*u = x*(y*w-a*s) := by
      unfold rel at *
      linear_combination hw - a*hs
    use (π s,π (-w))
    apply Prod.ext
    · have eu : -a*s-y*(-w) = u := by rw [mul_left_cancel₀ hx.ne_zero e2]; ring
      simpa [lower,hu] using congrArg π eu
    · have ev : x*s+b*(-w) = v := by linear_combination -hs
      simpa [lower,hv] using congrArg π ev
  · rintro ⟨q,rfl⟩
    have h := rel_image x y a b
    simp [aug,lower]
    linear_combination -q.2*h

omit [IsDomain S] in
theorem aug_image (p : Q F) :
    (∃ q, aug x y a b q = p) ↔ p ∈ Ideal.span {π x, π a} := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨⟨u,v⟩,rfl⟩
    exact ⟨u,v,by simp [aug,mul_comm]⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨(u,v),by simp [aug,mul_comm]⟩
end General

open Polynomial
variable (k : Type*) [Field k]
abbrev S := Polynomial (Polynomial (Polynomial k))
noncomputable def Xc : S k := X
noncomputable def Yc : S k := C X
noncomputable def Zc : S k := C (C X)

theorem cone_hyp (j l : ℕ) :
    rel (Xc k) (Yc k) (Zc k^j) (Zc k^l) ≠ 0 ∧
    Prime (Xc k) ∧ ¬ Xc k ∣ Zc k^j := by
  have hz : (C (X : Polynomial k) : Polynomial (Polynomial k)) ≠ 0 :=
    C_ne_zero.mpr X_ne_zero
  have e (n : ℕ) :
      (constantCoeff : S k →+* Polynomial (Polynomial k)) (Zc k ^ n) =
        (C (X : Polynomial k)) ^ n := by
    rw [map_pow]
    congr 1
    exact coeff_C_zero
  constructor
  · intro h
    have h0 := congrArg (constantCoeff : S k →+* Polynomial (Polynomial k)) h
    rw [rel,map_sub,map_mul,map_mul,e,e,map_zero] at h0
    have hx : (constantCoeff : S k →+* Polynomial (Polynomial k)) (Xc k) = 0 :=
      coeff_X_zero
    rw [hx,zero_mul,zero_sub,neg_eq_zero] at h0
    exact (mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hz)) h0
  · refine ⟨Polynomial.prime_X, ?_⟩
    intro h
    have hh : (constantCoeff : S k →+* Polynomial (Polynomial k)) (Zc k ^ j) = 0 :=
      X_dvd_iff.mp h
    rw [e] at hh
    exact pow_ne_zero _ hz hh

abbrev Cone (j l : ℕ) := Q (rel (Xc k) (Yc k) (Zc k^j) (Zc k^l))

theorem cone_exact (j l : ℕ) (p : Cone k j l × Cone k j l) :
    (lower (Xc k) (Yc k) (Zc k^j) (Zc k^l) p = (0,0) ↔
      ∃ q, upper (Xc k) (Yc k) (Zc k^j) (Zc k^l) q = p) ∧
    (upper (Xc k) (Yc k) (Zc k^j) (Zc k^l) p = (0,0) ↔
      ∃ q, lower (Xc k) (Yc k) (Zc k^j) (Zc k^l) q = p) ∧
    (aug (Xc k) (Yc k) (Zc k^j) (Zc k^l) p = 0 ↔
      ∃ q, lower (Xc k) (Yc k) (Zc k^j) (Zc k^l) q = p) := by
  obtain ⟨hf,hx,ha⟩ := cone_hyp k j l
  exact ⟨lower_exact _ _ _ _ hf p,upper_exact _ _ _ _ hf p,aug_exact _ _ _ _ hx ha p⟩

#print axioms lower_exact
#print axioms upper_exact
#print axioms aug_exact
#print axioms aug_image
#print axioms cone_hyp
#print axioms cone_exact
end AToricPeriodicExact419
