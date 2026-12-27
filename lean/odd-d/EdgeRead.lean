import EdgeFrame
namespace DFour.Odd.Edge
noncomputable section
open PowerSeries Orders Shift
variable {R : Type*} [CommRing R] {t k j y z u a' c : R} {i d a b l : ℕ}

/-- Raw comparisons with multiples of framed cycles modulo boundaries.
No choice of a divided matrix is used in these observations. -/
def Pairing (t : R) (i d : ℕ) (y z u c : R) :=
  ∀ v, ∃ w,
    (∃ h, dm y z u h=rawF y u (ip t i v)-t^i • mp t d w) ∧
    (∃ h, di y z u h=rawG y u (mp t d w)-t^d • ip t i (c • v))

def Double (t : R) (d : ℕ) (y z u c : R) :=
  ∀ v, ∃ w,
    (∃ h, dm y z u h=rawT z (mp t d v)-t^d • mp t d w) ∧
    (∃ h, dm y z u h=rawT z (mp t d w)-t^d • mp t d (c • v))

def Scalar (t : R) (d : ℕ) (y z u c : R) :=
  ∀ v, ∃ h, dm y z u h=rawT z (rawT z (mp t d v))-mp t d (c • v)

theorem scalar_read (h : Flat t a b i d y z u) :
    Scalar t d y z u c ↔ ∀ v : Four R, Agree t b (z • v) (c • v) := by
  apply forall_congr'
  intro v
  rw [h.meq,(descent y z u 0 _).2.1,←map_smul,←map_sub,h.mh.boundary]
  rfl

theorem raw_trans (e : y=t^i*t^d*k) (p : u=t^i*a') (v : V R) (w : Four R) :
    rawF y u (ip t i v)=mp t d (t^i • f a' 0 1 k v) ∧
    rawG y u (mp t d w)=ip t i (t^d • g a' 0 1 k w) := by
  rw [e,p]
  constructor <;> ext <;> simp [rawF,rawG,ip,mp,frame,f,g] <;> ring

theorem raw_end (e : z=t^(d+d)*j) (v : Four R) :
    rawT z (mp t d v)=mp t d (t^d • Shift.tau 0 1 j v) := by
  rw [e,pow_add]
  ext <;> simp [rawT,mp,frame,Shift.tau] <;> ring

theorem pair_read (h : Flat t a b i d y z u) (e : y=t^i*t^d*k) (p : u=t^i*a')
    (hi : i+l=b) (hd : d+l=a) (si : Safe t i l (Four R)) (sd : Safe t d l (V R)) :
    Pairing t i d y z u c ↔ ∀ v : V R, Agree t l (k • v) (c • v) := by
  apply forall_congr'
  intro v
  have gt (x y : Four R) (r : Agree t l x y) : Agree t l (g a' 0 1 k x) (g a' 0 1 k y) := by
    simpa using (moveG (s:=0) (a:=a') (b:=0) (k:=k) r)
  have gf : g a' 0 1 k (f a' 0 1 k v)=k • v := by ext <;> simp [f,g]
  rw [←gf]
  simp only [h.meq,h.ieq,(raw_trans e p v 0).1,
    (fun w => (raw_trans e p v w).2),read h.mh hi si,read h.ih hd sd]
  constructor
  · rintro ⟨w,hw,hw'⟩
    exact chain_rel (gt _ _ hw) hw'
  exact fun hv => ⟨_,⟨0,by rw [smul_zero,sub_self]⟩,hv⟩

theorem double_read (h : Flat t a b i d y z u) (e : z=t^(d+d)*j)
    (hd : d+l=b) (sd : Safe t d l (Four R)) :
    Double t d y z u c ↔ ∀ v : Four R, Agree t l (j • v) (c • v) := by
  apply forall_congr'
  intro v
  have gt (x y : Four R) (r : Agree t l x y) : Agree t l (Shift.tau 0 1 j x) (Shift.tau 0 1 j y) := by
    simpa using (moveT (s:=0) (b:=0) (j:=j) r)
  have tau2 : Shift.tau 0 1 j (Shift.tau 0 1 j v)=j • v := by ext <;> simp [Shift.tau]
  rw [←tau2]
  simp only [h.meq,raw_end e,read h.mh hd sd]
  constructor
  · rintro ⟨w,hw,hw'⟩
    exact chain_rel (gt _ _ hw) hw'
  exact fun hv => ⟨_,⟨0,by rw [smul_zero,sub_self]⟩,hv⟩

end
end DFour.Odd.Edge
#print axioms DFour.Odd.Edge.scalar_read
#print axioms DFour.Odd.Edge.raw_trans
#print axioms DFour.Odd.Edge.raw_end
#print axioms DFour.Odd.Edge.pair_read
#print axioms DFour.Odd.Edge.double_read
