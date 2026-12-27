import OddSpin
namespace DFour.Odd
noncomputable section
variable {R : Type*} [CommRing R]

abbrev Four (R : Type*) := (R × R) × (R × R)

/-- Both d matrices are conjugated by diag(1,-1), so the shear
for the K pivot has the positive upper-right sign. u=z^(m-1). -/
def rawF (y u : R) (v : V R) : Four R := ((-y*v.2,0),(-v.1,u*v.2))
def rawG (y u : R) (v : Four R) : V R := (u*v.1.2-y*v.2.1,-v.1.1)
def rawT (z : R) (v : Four R) : Four R := ((-z*v.2.1,z*v.2.2),(-v.1.1,v.1.2))

theorem descent (y z u : R) (v : V R) (w : Four R) :
    rawG y u (rawF y u v)=y • v ∧ rawT z (rawT z w)=z • w ∧
    rawG y u (rawT z (rawF y u v))=mat 0 (-(y^2-z*u^2)) (-z) 0 v := by
  refine ⟨?_,?_,?_⟩ <;> ext <;> simp [rawF,rawG,rawT,mat]
  ring

def shear (b : R) (v : Four R) : Four R :=
  ((v.1.1-b*v.2.2,v.1.2+b*v.2.1),v.2)
def shearT (b z : R) (v : Four R) : Four R :=
  ((b*v.1.2-(z-b^2)*v.2.1,b*v.1.1+(z-b^2)*v.2.2),
   (-v.1.1+b*v.2.2,v.1.2+b*v.2.1))

theorem shear_signs (b z : R) (w : Four R) :
    shear (-b) (shear b w)=w ∧ shear (-b) (rawT z (shear b w))=shearT b z w := by
  constructor <;> ext <;> simp [shear,rawT,shearT] <;> ring

def winF (c t : R) (v : V R) : Four R := ((-2*c*t*v.2,v.1),(-t*v.1,v.2))
def winG (c t : R) (w : Four R) : V R := (w.1.2-2*c*t*w.2.1,-t*w.1.1+w.2.2)
def winT (c t : R) (w : Four R) : Four R :=
  ((w.1.2-2*c*t*w.2.1,w.1.1+2*c*t*w.2.2),(-t*w.1.1+w.2.2,t*w.1.2+w.2.1))

theorem descent_window (c t : R) (nil : t^2=0) (v : V R) (w : Four R) :
    winG c t (winF c t v)=v ∧ winT c t (winT c t w)=w ∧
    winG c t (winT c t (winF c t v))=t • block 0 c 1 v := by
  refine ⟨?_,?_,?_⟩
  · apply Prod.ext <;> simp [winF,winG]
    · linear_combination 2*c*v.1*nil
    · linear_combination 2*c*v.2*nil
  · ext <;> simp [winT]
    · linear_combination 2*c*w.1.1*nil
    · linear_combination 2*c*w.1.2*nil
    · linear_combination 2*c*w.2.1*nil
    · linear_combination 2*c*w.2.2*nil
  ext <;> simp [winF,winG,winT,block,mat]
  · linear_combination 4*c^2*t*v.2*nil
  · linear_combination 2*c*t*v.1*nil

def gauge (u : R) (w : Four R) : Four R :=
  ((w.1.1-u*w.2.2,w.1.2+u*w.2.1),w.2)

theorem blind (c d t : R) (nil : t^2=0) (v : V R) (w : Four R) :
    let u := 2*(d-c)*t
    gauge (-u) (gauge u w)=w ∧ gauge u (winF c t v)=winF d t v ∧
    winG d t (gauge u w)=winG c t w := by
  intro u
  refine ⟨(shear_signs u 0 w).1,?_,?_⟩
  · ext <;> simp [gauge,winF,u]
    · ring
    · linear_combination 2*(d-c)*v.1*nil
  ext <;> simp [gauge,winG,u]
  · ring
  · linear_combination -2*(d-c)*w.2.2*nil

/-- The first digit of the loop obstructs an intertwiner. -/
theorem distinguish {k : Type*} [Field k] [NeZero (2:k)] {c d : k}
    (j : V k ≃ₗ[k] V k) (inter : ∀ v, j (block 0 c 1 v)=block 0 d 1 (j v)) :
    c=d := by
  have eq := inter (block 0 c 1 (j.symm (1,0)))
  rw [square_digit,inter,square_digit,map_smul,LinearEquiv.apply_symm_apply] at eq
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  simpa using congrArg Prod.fst eq

end
end DFour.Odd


#print axioms DFour.Odd.descent
#print axioms DFour.Odd.shear_signs
#print axioms DFour.Odd.descent_window
#print axioms DFour.Odd.blind
#print axioms DFour.Odd.distinguish
