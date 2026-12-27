import ShiftRead
import OddGeometry
namespace DFour.Odd.Shift
noncomputable section
open PowerSeries Orders
variable {K : Type*} [Field K] {n l q m s : ℕ} {A U L : K⟦X⟧}

theorem scalar {d : ℕ} (hd : d≤n) (E W : K⟦X⟧) :
    Agree (cut (k:=K) n X) d (cut n E, (0:ModT K n)) (cut n W,0) ↔ X^d ∣ E-W := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨p,hp⟩ := (show Function.Surjective (cut (k:=K) n) from Ideal.Quotient.mk_surjective) v.1
    have e : cut n E - cut n W = (cut n X)^d*v.1 := congrArg Prod.fst h
    have e' : X^n ∣ E-W-X^d*p := by rw [←null_iff,map_sub,map_sub,map_mul,map_pow,hp,e,sub_self]
    simpa using dvd_add (dvd_trans (pow_dvd_pow _ hd) e') (dvd_mul_right (X^d) p)
  rintro ⟨p,hp⟩
  refine ⟨(cut n p,0),?_⟩
  apply Prod.ext
  · change cut n E-cut n W=(cut n X)^d*cut n p
    rw [←map_sub,hp,map_mul,map_pow]
  simp

def Sees (l q s n m : ℕ) (A U : K⟦X⟧) (b : ModT K n) (W : K⟦X⟧) :=
  Reads (cut n X) l q s (cut n A) (cut n U) (cut n (A^m)) b (1,0) (cut n W,0)

/-- The only inputs to Sees are the frames and the evaluated arrows.
Here b is the pivot coefficient A^(m+1)/U reduced modulo X^n. -/
theorem signal (hA : IsUnit A) (hU : IsUnit U) (tie : U^2-A^(m+m+1)=(X^s)^2*L)
    (hn : l+q+q+s=n) (big : q+q≤l) (hs : s≤q) :
    ∃ b : ModT K n, cut n U*b=cut n (A^(m+1)) ∧
      (∃ k j, Computed (cut n X) l q s (cut n A) (cut n U) (cut n (A^m)) b k j) ∧
      ∀ W, Sees l q s n m A U b W ↔ X^(q-s) ∣ A*L-W := by
  have ht : cut n U^2-cut n A*(cut n (A^m))^2=(cut n X^s)^2*cut n L := by
    have e : A^(m+m+1)=A*(A^m)^2 := by rw [pow_succ',pow_add,sq]
    rw [e] at tie
    simpa only [map_sub,map_pow,map_mul] using congrArg (cut n) tie
  obtain ⟨b,k,j,h⟩ := data_of_tie (hA.map (cut n)) (hU.map (cut n)) ht l q
  have R := evaluated_homology hn big h
  refine ⟨b,by rw [←h.mul,←map_mul,pow_succ'],⟨k,j,R⟩,?_⟩
  intro W
  have sf := safe_pair (safe_cyclic (k:=K) (b:=n) (d:=s) (l:=q-s) (by omega))
  rw [Sees,reads_iff h R (by omega) hs sf,←map_mul]
  simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero] using
    (scalar (n:=n) (d:=q-s) (by omega) (A*L) W)

theorem coordinates (big : q+q≤l) (hl : l=(m+m)*q) (hn : l+q+q+s=n) (hs : 0<s)
    (hA : IsUnit A) (hU : IsUnit U) (tie : U^2-A^(m+m+1)=(X^s)^2*L) :
    let z := X^(q+q)*A
    let y := X^(l+q)*U
    Tie (m+m+1) n (q+q) (l+q) y z ∧ z*(y^2-z^(m+m+1))=X^(2*n)*(A*L) ∧
      z^m=X^l*A^m := by
  intro z y
  have rel : (q+q)*(m+m+1)=l+q+(l+q) := by rw [hl];ring
  have sub : y^2-z^(m+m+1)=X^(l+q+(l+q))*(X^s)^2*L := by
    unfold y z
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,rel,Nat.mul_two,←mul_sub,tie,mul_assoc]
  refine ⟨⟨⟨A,hA,rfl⟩,⟨U,hU,rfl⟩,rel,?_,by omega,?_⟩,?_,?_⟩
  · omega
  · rw [sub,←pow_mul,←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  · rw [sub,←pow_mul]
    unfold z
    rw [show 2*n=(q+q)+(l+q+(l+q))+s*2 by omega,pow_add _ _ (s*2),pow_add _ (q+q)]
    ring
  · unfold z
    rw [mul_pow,←pow_mul,show (q+q)*m=l by rw [hl];ring]

end
end DFour.Odd.Shift
namespace DFour.Odd.Shift
noncomputable section
open PowerSeries Orders
variable {K : Type*} [Field K] [NeZero (2:K)] {n l q m s : ℕ} {A U L x : K⟦X⟧}

def Result (p n d : ℕ) (x y z W : K⟦X⟧) :=
  (X^d ∣ W ∧ Arc p n x y z) ∨
  ∃ i < d, ∃ e : K⟦X⟧, IsUnit e ∧ W=X^i*e ∧
    Decides p n x y z (Profile.Fits i (constantCoeff K e)) (2*n+i)

theorem outcome (big : q+q≤l) (hl : l=(m+m)*q) (hn : l+q+q+s=n) (hs : 0<s)
    (sq : s<q) (hx : X^n ∣ x) (hA : IsUnit A) (hU : IsUnit U)
    (tie : U^2-A^(m+m+1)=(X^s)^2*L)
    {W : K⟦X⟧} (hw : X^(q-s) ∣ A*L-W) :
    Result (m+m+1) n (q-s) x (X^(l+q)*U) (X^(q+q)*A) W := by
  obtain ⟨ht,prod,_⟩ := coordinates big hl hn hs hA hU tie
  by_cases dv : X^(q-s) ∣ W
  · refine Or.inl ⟨dv,full_cancel hx ht ?_⟩
    rw [prod,show q+q+(n+(l+q))=2*n+(q-s) by omega,pow_add]
    exact mul_dvd_mul (dvd_refl _) (by simpa using dvd_add hw dv)
  obtain ⟨i,hi,e,he,hw'⟩ := DJet.truncated dv
  obtain ⟨u,hu⟩ := hw
  let E := e+X^(q-s-i)*u
  have cc : constantCoeff K E=constantCoeff K e := by
    simp [E,zero_pow (show q-s-i≠0 by omega)]
  have unit : IsUnit E := by rwa [isUnit_iff_constantCoeff,cc,←isUnit_iff_constantCoeff]
  have eq : A*L=X^i*E := by
    unfold E
    rw [mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le hi.le,←hw',←hu]
    ring
  rw [eq,←mul_assoc,←pow_add] at prod
  have test := finite_cancel hx ht (by omega : 2*n+i<q+q+(n+(l+q))) prod unit
  rw [Nat.add_sub_cancel_left,cc,and_iff_right (by omega : 2*n≤2*n+i)] at test
  exact Or.inr ⟨i,hi,e,he,hw',test⟩

theorem detector (hm : 0<m) (hs : 0<s) (sq : s<q)
    (hl : l=(m+m)*q) (hn : l+q+q+s=n) (hx : X^n ∣ x)
    (hA : IsUnit A) (hU : IsUnit U) (tie : U^2-A^(m+m+1)=(X^s)^2*L) :
    ∃ b : ModT K n, cut n U*b=cut n (A^(m+1)) ∧
      (∃ k j, Computed (cut n X) l q s (cut n A) (cut n U) (cut n (A^m)) b k j) ∧
      Sees l q s n m A U b (A*L) ∧
      ∀ W, Sees l q s n m A U b W →
        Result (m+m+1) n (q-s) x (X^(l+q)*U) (X^(q+q)*A) W := by
  have big : q+q≤l := by
    rw [hl,add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hm) (Nat.le_mul_of_pos_left _ hm)
  obtain ⟨b,hb,hcmp,rd⟩ := signal hA hU tie hn big sq.le
  exact ⟨b,hb,hcmp,(rd _).mpr (by simp),fun W hw =>
    outcome big hl hn hs sq hx hA hU tie ((rd W).mp hw)⟩

end
end DFour.Odd.Shift
#print axioms DFour.Odd.Shift.scalar
#print axioms DFour.Odd.Shift.signal
#print axioms DFour.Odd.Shift.coordinates
#print axioms DFour.Odd.Shift.outcome
#print axioms DFour.Odd.Shift.detector
