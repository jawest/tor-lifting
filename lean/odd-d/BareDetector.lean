import BareLayer
import BareArc

namespace DFour.Odd.Bare
noncomputable section
open PowerSeries Orders Shift Wide
variable {K : Type*} [Field K] {N a m : ℕ} {x y z Z B : K⟦X⟧}

/-- The jet condition in the branch x=y=0 in D_N. -/
theorem initial (m : ℕ) (hx : X^N ∣ x) (hy : X^N ∣ y) :
    X^N ∣ F (m+m+1) x y z ↔ X^N ∣ (z^(m+1))^2 := by
  have d : X^N ∣ x^2-z*y^2 := by
    rw [sq,sq];exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hy _) _)
  rw [pow_form]
  exact ⟨fun h => by simpa using dvd_sub h d,dvd_add d⟩

theorem visible (m : ℕ) (unit : IsUnit B) (ez : z=X^a*B) :
    DJet.Val (z^(m+1)) (a*(m+1)) := by
  exact ⟨B^(m+1),unit.pow _,by rw [ez,mul_pow,←pow_mul]⟩

theorem invisible (m : ℕ) (hx : X^N ∣ x) (hy : X^N ∣ y) (hz : X^N ∣ z) :
    Arc (m+m+1) N x y z :=
  ⟨0,0,0,by simpa using hx,by simpa using hy,by simpa using hz,by simp [F]⟩

def Reads (p z c : ModT K N) : Prop := ∀ v, action p z (action p z v)=c • v

def ExactExp (p : ModT K N) (d : ℕ) := ∀ i, Kills (cut N X) p i ↔ d ≤ i

/-- The label is the endomorphism induced by the raw descent tau.
Only its square is needed, at full exponent. -/
def Report (m N : ℕ) (x y z : K⟦X⟧) :=
  let p := cut N (z^(m+1))
  ∃ E, ExactExp p E ∧
    ((E<N ∧ Decides (m+m+1) N x y z False (N+E)) ∨
    (E=N ∧ (∀ c, Reads p (cut N z) c ↔ cut N z=c) ∧
      ∀ Z : K⟦X⟧, Reads p (cut N z) (cut N Z) →
        ((X^N ∣ Z ∧ Arc (m+m+1) N x y z) ∨
        ∃ a<N, ∃ D : K⟦X⟧, IsUnit D ∧ Z=X^a*D ∧
           Decides (m+m+1) N x y z (Pass N a (a*(m+1)) (constantCoeff K D))
             (a*(m+1)+a*(m+1)))))

variable [NeZero (2:K)]

theorem plateau (m : ℕ) (hx : X^N ∣ x) (hy : X^N ∣ y)
    (hp : cut N (z^(m+1))=0) : Report m N x y z := by
  have hd : Depth (cut N X) N (cut N (z^(m+1))) N :=
    ⟨le_rfl,1,isUnit_one,by rw [hp,mul_one,←map_pow,(null_iff _).mpr dvd_rfl]⟩
  refine ⟨N,fun i => (exponent hd (by omega) i).trans (by omega),
    Or.inr ⟨rfl,fun c => reads_z hp c,?_⟩⟩
  intro Z rd
  have dz : X^N ∣ Z-z := by rw [←null_iff,map_sub,←(reads_z hp _).mp rd,sub_self]
  by_cases hz : X^N ∣ z
  · exact Or.inl ⟨by simpa using dvd_add dz hz,invisible m hx hy hz⟩
  obtain ⟨a,ha,B,u,ez⟩ := DJet.truncated hz
  obtain ⟨D,hD,eD,cc⟩ := unchanged ha u ez dz
  exact Or.inr ⟨a,ha,D,hD,eD,by rw [cc];exact decision m ha u ez hx hy⟩

theorem detector (m : ℕ) (hx : X^N ∣ x) (hy : X^N ∣ y)
    (jet : X^N ∣ F (m+m+1) x y z) : Report m N x y z := by
  by_cases hp : cut N (z^(m+1))=0
  · exact plateau m hx hy hp
  have small : ¬X^N ∣ z^(m+1) := mt (null_iff _).mpr hp
  have hz : ¬X^N ∣ z := fun d => small (by rw [pow_succ];exact dvd_mul_of_dvd_right d _)
  obtain ⟨a,ha,B,u,ez⟩ := DJet.truncated hz
  have v := visible m u ez
  have lt := mt v.dvd.mpr small
  have valid := (v.mul v).dvd.mp (by rw [←sq];exact (initial m hx hy).mp jet : X^N ∣ z^(m+1)*z^(m+1))
  have h := dep_cut v N
  rw [min_eq_right (by omega)] at h
  refine ⟨_,fun i => exponent h valid i,Or.inl ⟨by omega,?_⟩⟩
  have test := decision m ha u ez hx hy
  have no : ¬Pass N a (a*(m+1)) (constantCoeff K B) := fun e => lt e.1
  rw [Nat.add_sub_of_le valid]
  rwa [iff_false_intro no] at test

end
end DFour.Odd.Bare
#print axioms DFour.Odd.Bare.initial
#print axioms DFour.Odd.Bare.visible
#print axioms DFour.Odd.Bare.invisible
#print axioms DFour.Odd.Bare.plateau
#print axioms DFour.Odd.Bare.detector
