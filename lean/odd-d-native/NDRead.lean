import NDDiagram
import NDSurface

namespace OddDerived
noncomputable section
open PowerSeries DFour DFour.Orders DFour.Odd DFour.Odd.Vis
set_option maxHeartbeats 600000

namespace Diagram
variable {B : Type} [CommRing B] (D : Diagram B) (t : B)
def endpt (a j : ℕ) :=
  if j=0 then True else if j≤a then ¬∀ v : D.P, t^(j-1) • v=0
    else ¬∀ v : D.M, t^(j-1) • v=0
def basicD (a b j : ℕ) :=
  D.endpt t a (min j (max a b)) ∧ (max a b<j → ∀ v, t^(a+b-j) • D.f v=0)
def read (m a b j : ℕ) :=
  let c := a*(m+1)
  if j≤c then D.basicD t a b j
  else b+b=a*(m+m+1) ∧ D.basicD t a b c ∧
    Route D.f D.t D.g (t^(a*m)) (t^(a/2)) (t^(j-c))
end Diagram

variable {k : Type} [Field k] {n m l a b : ℕ} {x y z : k⟦X⟧}

theorem from_match {D : Diagram (ModT k n)}
    (h : Matches D (cut n x) (cut n y) (cut n z) (cut n (z^m))) (j : ℕ) :
    D.read (cut n X) m a b j ↔ Detect n m a b j x y z := by
  have bh (v : ℕ) : D.basicD (cut n X) a b v ↔ Basic n a b v x y z (z^m) := by
    simp only [Diagram.basicD,Diagram.endpt,Endpoint,Basic,ITest,MTest,Vis.Test,map_pow,map_mul,
      map_sub] at *
    have h1 := (h.widths ((cut n X)^(min v (max a b)-1))).1
    have h2 := (h.widths ((cut n X)^(min v (max a b)-1))).2.1
    have h3 := (h.widths ((cut n X)^(a+b-v))).2.2
    simp only [h1,h2,h3]
  simp only [Diagram.read,Detect,bh,Signal,h.route]

def Eval (ρ : Surf k m →+* ModT k n) (x y z : k⟦X⟧) :=
  ρ (xx k m)=cut n x ∧ ρ (yy k m)=cut n y ∧ ρ (zz k m)=cut n z ∧ ρ (uu k m)=cut n (z^m)

abbrev evaluated (ρ : Surf k m →+* ModT k n) := derived (valid k m) ρ

theorem comparison (ρ : Surf k m →+* ModT k n) (ev : Eval ρ x y z) :
    Matches (evaluated ρ) (cut n x) (cut n y) (cut n z) (cut n (z^m)) := by
  rw [←ev.1,←ev.2.1,←ev.2.2.1,←ev.2.2.2]
  exact realizes _ _

theorem visible [NeZero (2:k)] (hm : 0<m) (ox : DJet.Val x l) (ln : l<n)
    (oz : Tr n a z) (oy : Tr n b y) (hj : X^n ∣ F (m+m+1) x y z) :
    ∃ ρ : Surf k m →+* ModT k n, Eval ρ x y z ∧
      let read := (evaluated ρ).read (cut n X) m a b
      let L := depth (m+m+1) l a b
      (Arc (m+m+1) n x y z ↔ read L) ∧
      (∀ i, At (m+m+1) n (n+i) x y z ↔ read (min i L)) ∧
      ∀ j, (Jacobian (m+m+1) j x y z ∧ X^(n+j) ∣ F (m+m+1) x y z) ↔ j≤L ∧ read j := by
  obtain ⟨ρ,h⟩ := jet (m:=m) hj
  have eq := from_match (a:=a) (b:=b) (comparison ρ h)
  obtain ⟨h1,h2⟩ := full_detector hm ox ln oz oy hj
  exact ⟨ρ,h,h1.trans (eq _).symm,fun i => (h2 i).trans (eq _).symm,
    fun j => (full_margin hm ox ln oz oy hj j).trans (and_congr_right fun _ => (eq j).symm)⟩
end
end OddDerived
