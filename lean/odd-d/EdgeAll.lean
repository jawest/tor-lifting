import EdgeNegative
import WideDecision
import BareDetector
namespace DFour.Odd.Edge
noncomputable section
open PowerSeries Orders Shift
variable {K : Type*} [Field K] [NeZero (2:K)]
    {n m a b : ℕ} {x y z A U : K⟦X⟧}

def LeftDecision (n m a b : ℕ) (x y z : K⟦X⟧) :=
  let H := a+(b+b)
  let sees := ShowA n (n-b) a y z (z^m)
  (H<2*n ∧ Decides (m+m+1) n x y z False H) ∨
  (2*n≤H ∧ Flat (cut n X) a b (n-a) (n-b) (cut n y) (cut n z) (cut n (z^m)) ∧
    (∃ D, sees D) ∧ ∀ D, sees D →
      Decides (m+m+1) n x y z (Even a ∧ ∃ w : K, w^2=constantCoeff K D) H)

theorem left_decision (va : a<n) (vb : b<n) (hA : IsUnit A) (hU : IsUnit U)
    (ez : z=X^a*A) (ey : y=X^b*U) (hx : X^n ∣ x) (lt : b+b<a*(m+m+1)) :
    LeftDecision n m a b x y z := by
  have g := left_rule va vb hA hU ez ey hx lt
  by_cases ge : 2*n≤a+(b+b)
  case neg =>
    refine Or.inl ⟨by omega,?_⟩
    simpa only [ge,false_and] using g
  obtain ⟨h,rd⟩ := dominant va vb hA hU ez ey lt ge
  refine Or.inr ⟨ge,h,⟨A,(rd _).mpr (by simp)⟩,?_⟩
  intro D hd
  have dv : X ∣ A-D := dvd_trans (dvd_pow_self _ (show n-a≠0 by omega)) ((rd _).mp hd)
  rw [X_dvd_iff,map_sub,sub_eq_zero] at dv
  rwa [dv,and_iff_right ge] at g

def ByOrder (n m a b : ℕ) (x y z A U : K⟦X⟧) :=
  (b+b<a*(m+m+1) ∧ LeftDecision n m a b x y z) ∨
  (a*(m+m+1)<b+b ∧
    Decides (m+m+1) n x y z (2*n≤2*(a*(m+1)) ∧ Bare.Minus K) (2*(a*(m+1)))) ∨
  (∃ q l, a=q+q ∧ b=l+q ∧ l=(m+m)*q ∧
    ((∃ e, 0<e ∧ e<q ∧ n+e=l+q+q ∧ PairDecision l q e n m x y z) ∨
     (∃ s, l+q+q+s=n ∧ Wide.Decision l q s n m A U x)))

theorem visible (hm : 0<m) (va : a<n) (vb : b<n) (hA : IsUnit A) (hU : IsUnit U)
    (ez : z=X^a*A) (ey : y=X^b*U) (hx : X^n ∣ x) (jet : X^n ∣ F (m+m+1) x y z) :
    ByOrder n m a b x y z A U := by
  by_cases lt : b+b<a*(m+m+1)
  · exact Or.inl ⟨lt,left_decision va vb hA hU ez ey hx lt⟩
  by_cases gt : a*(m+m+1)<b+b
  · exact Or.inr (Or.inl ⟨gt,right_rule va vb hA hU ez ey hx gt⟩)
  have tie : b+b=a*(m+m+1) := by omega
  have par : ∃ q, a=q+q := by
    rw [Nat.mul_succ,mul_add] at tie
    exact ⟨a/2,by omega⟩
  obtain ⟨q,rfl⟩ := par
  let l := (m+m)*q
  have big : q+q≤l := by
    unfold l;rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hm) (Nat.le_mul_of_pos_left _ hm)
  have eb : b=l+q := by
    rw [show (q+q)*(m+m+1)=l+q+(l+q) by unfold l;ring] at tie
    omega
  refine Or.inr (Or.inr ⟨q,l,rfl,eb,rfl,?_⟩)
  rw [eb] at ey
  subst z y
  by_cases neg : n<l+q+q
  · exact Or.inl ⟨l+q+q-n,by omega,by omega,by omega,
      pair_decision big rfl (by omega) (by omega) hx hA hU⟩
  exact Or.inr ⟨n-(l+q+q),by omega,Wide.detector hm rfl (by omega) (by omega) hx hA hU jet⟩

/-- Complete dispatch with the truncated y,z orders supplied. -/
theorem detector (hm : 0<m) (hx : X^n ∣ x) (jet : X^n ∣ F (m+m+1) x y z) :
    (X^n ∣ z ∧ Arc (m+m+1) n x y z) ∨
    (¬X^n ∣ z ∧ X^n ∣ y ∧ Bare.Report m n x y z) ∨
    (∃ a<n, ∃ b<n, ∃ A U, IsUnit A ∧ IsUnit U ∧ z=X^a*A ∧ y=X^b*U ∧
      ByOrder n m a b x y z A U) := by
  by_cases hz : X^n ∣ z
  · exact Or.inl ⟨hz,zero_z hx hz _ _⟩
  by_cases hy : X^n ∣ y
  · exact Or.inr (Or.inl ⟨hz,hy,Bare.detector m hx hy jet⟩)
  obtain ⟨a,ha,A,hA,ez⟩ := DJet.truncated hz
  obtain ⟨b,hb,U,hU,ey⟩ := DJet.truncated hy
  exact Or.inr (Or.inr ⟨a,ha,b,hb,A,U,hA,hU,ez,ey,visible hm ha hb hA hU ez ey hx jet⟩)
end
end DFour.Odd.Edge
#print axioms DFour.Odd.Edge.left_decision
#print axioms DFour.Odd.Edge.visible
#print axioms DFour.Odd.Edge.detector
