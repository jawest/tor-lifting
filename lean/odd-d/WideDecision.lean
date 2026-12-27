import WideProbe
import WideLoop
import WideGeom

namespace DFour.Odd.Wide
noncomputable section
open PowerSeries Orders Shift
variable {K : Type*} [Field K] {n l q m s i : ℕ} {A U x : K⟦X⟧}

def Measures (l q s n m : ℕ) (A U : K⟦X⟧) (b : ModT K n) :=
  Deep (cut n X) l q s (cut n A) (cut n U) (cut n (A^m)) b

def ExactExp (T : ℕ → Prop) (a : ℕ) := ∀ e, T e ↔ a≤e

def DeepIndex (l q s n m : ℕ) (A U : K⟦X⟧) (b : ModT K n) (v : ℕ) :=
  v ≤ min q s ∧ ∀ e≤min q s, Measures l q s n m A U b e ↔ e≤v

theorem start (hl : l=(m+m)*q) (big : q+q≤l)
    (hn : l+q+q+s=n) (vis : 0<q+s)
    (hx : X^n ∣ x) (hA : IsUnit A) (hU : IsUnit U)
    (cap : Capped (U^2-A^(m+m+1)) (q+s) i)
    (jet : X^n ∣ F (m+m+1) x (X^(l+q)*U) (X^(q+q)*A)) :
    n≤2*(l+q+q)+i := by
  have prod := (geom big hl hn vis hA hU).2.1
  rw [F,prod] at jet
  have dp := dvd_sub (dvd_mul_of_dvd_left hx x) jet
  rw [←sq,sub_sub_cancel,show X^(2*(l+q+q))*(A*(U^2-A^(m+m+1)))=
      X^(2*(l+q+q))*(U^2-A^(m+m+1))*A by ring] at dp
  exact (cap_mul cap (by omega)).mp (DJet.drop_unit hA dp)

theorem measured (big : q+q≤l) (hn : l+q+q+s=n)
    (hA : IsUnit A) (hU : IsUnit U) (cap : Capped (U^2-A^(m+m+1)) (q+s) i)
    (jet : n≤2*(l+q+q)+i) :
    ExactExp (EndTest n l q A U (A^m)) (min (l+q) (2*(l+q+q)+i-n)) ∧
    (s≤q+i → ExactExp (ImageTest n l q A U (A^m)) (q+(s-i))) ∧
    (s ≤ i → ∃ b : ModT K n, cut n U*b=cut n (A^(m+1)) ∧
      (∃ k j, Computed (cut n X) l q s (cut n A) (cut n U) (cut n (A^m)) b k j) ∧
      DeepIndex l q s n m A U b (min (min q s) (i-s))) := by
  have e : A^(m+m+1)=A*(A^m)^2 := by rw [pow_succ',pow_add,sq]
  rw [e] at cap
  refine ⟨fun d => (end_test hn hA hU cap d).trans (by omega),
    fun hp d => (image_test hn big hA hU (hA.pow _) cap hp d).trans (by omega),?_⟩
  intro hs
  obtain ⟨L,eq⟩ := (cap_test cap (by omega : s≤q+s)).mpr hs
  obtain ⟨b,hb,cmp,_,rd⟩ := window hA hU eq hn big
  refine ⟨b,by rwa [pow_succ'],cmp,min_le_left _ _,?_⟩
  intro d hd
  exact (rd d hd).trans ((cap_test cap (by omega)).trans (by omega))

variable [NeZero (2:K)]

/-- Branches are selected by the annihilator exponents and observable
depth, without using the order of V as an input to the decision. -/
def Decision (l q s n m : ℕ) (A U x : K⟦X⟧) :=
  let y := X^(l+q)*U
  let z := X^(q+q)*A
  let fail := Decides (m+m+1) n x y z False
  let arc := Arc (m+m+1) n x y z
  ∃ E, ExactExp (EndTest n l q A U (A^m)) E ∧
    ((E<l+q ∧ fail (n+E)) ∨
    (E=l+q ∧ ∃ I, ExactExp (ImageTest n l q A U (A^m)) I ∧
      ((q<I ∧ fail (2*(l+q+q)+(q+s-I))) ∨
      (I=q ∧ ∃ b : ModT K n, cut n U*b=cut n (A^(m+1)) ∧
        (∃ k j, Computed (cut n X) l q s (cut n A) (cut n U) (cut n (A^m)) b k j) ∧
        ∃ v, DeepIndex l q s n m A U b v ∧
          ((v<min q s ∧ fail (2*(l+q+q)+(s+v))) ∨
           (v=min q s ∧ ((q≤s ∧ arc) ∨
            (s<q ∧ (∃ W, Sees l q s n m A U b W) ∧
             ∀ W, Sees l q s n m A U b W → Result (m+m+1) n (q-s) x y z W))))))))
theorem detector (hm : 0<m) (hl : l=(m+m)*q)
    (hn : l+q+q+s=n) (vis : 0<q+s)
    (hx : X^n ∣ x) (hA : IsUnit A) (hU : IsUnit U)
    (jet : X^n ∣ F (m+m+1) x (X^(l+q)*U) (X^(q+q)*A)) :
    Decision l q s n m A U x := by
  have big : q+q≤l := by
    rw [hl,add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hm) (Nat.le_mul_of_pos_left _ hm)
  obtain ⟨i,cap⟩ := cap_exists (U^2-A^(m+m+1)) (q+s)
  have ge := start hl big hn vis hx hA hU cap jet
  obtain ⟨ep,im,lp⟩ := measured big hn hA hU cap ge
  have ci := cap.1
  have fail (hi : i<q+s) (he : i<2*s) :
      Decides (m+m+1) n x (X^(l+q)*U) (X^(q+q)*A) False (2*(l+q+q)+i) :=
    short big hl hn hx hA hU hi he (cap.2.resolve_right (by rintro ⟨eq,_⟩;omega))
  refine ⟨_,ep,?_⟩
  by_cases plate : s≤q+i
  case neg =>
    refine Or.inl ⟨by omega,?_⟩
    rw [show n+min (l+q) (2*(l+q+q)+i-n)=2*(l+q+q)+i by omega]
    exact fail (by omega) (by omega)
  refine Or.inr ⟨by omega,_,im plate,?_⟩
  by_cases small : i<s
  · refine Or.inl ⟨by omega,?_⟩
    rw [show q+s-(q+(s-i))=i by omega]
    exact fail (by omega) (by omega)
  obtain ⟨b,hb,cmp,depth⟩ := lp (by omega)
  refine Or.inr ⟨by omega,b,hb,cmp,_,depth,?_⟩
  by_cases low : i-s<min q s
  · refine Or.inl ⟨by omega,?_⟩
    rw [show s+min (min q s) (i-s)=i by omega]
    exact fail (by omega) (by omega)
  refine Or.inr ⟨by omega,?_⟩
  rcases le_or_gt q s with long|sh
  · exact Or.inl ⟨long,repair big hl hn vis hx hA hU ((cap_test cap le_rfl).mpr (by omega))⟩
  obtain ⟨L,hL⟩ := (cap_test cap (by omega : s+s≤q+s)).mpr (by omega)
  rw [pow_add _ s s,←sq] at hL
  obtain ⟨b',hb',_,read⟩ := signal hA hU hL hn big sh.le
  have bb : b'=b := (hU.map (cut n)).mul_right_inj.mp (hb'.trans hb.symm)
  subst b'
  exact Or.inr ⟨sh,⟨A*L,(read _).mpr (by simp)⟩,
    fun W h => outcome big hl hn sh hx hA hU hL ((read W).mp h)⟩

end
end DFour.Odd.Wide
#print axioms DFour.Odd.Wide.start
#print axioms DFour.Odd.Wide.measured
#print axioms DFour.Odd.Wide.detector
