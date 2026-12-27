import SYProject
import SYRead

namespace SmithJet.Sym
open Matrix PowerSeries
noncomputable section
variable {m n N r p : ℕ} {a : ℕ → ℕ} {k : Type} [Field k]

def Realize (A : Mat m n (ModT k N)) (r : ℕ)
    (condition : Mat m n k⟦X⟧ → Prop) (x : k⟦X⟧) : Prop :=
  ∃ M : Mat m n k⟦X⟧, M.map (cut N)=A ∧ condition M ∧ Minors x (r+1) M

def Lift (A : Mat m n (ModT k N)) (r p : ℕ) :=
  Realize A r (fun _ => True) (X^p)
def Arc (A : Mat m n (ModT k N)) (r : ℕ) :=
  Realize A r (fun _ => True) 0

def SymLift (Y : Mat n n (ModT k N)) (r p : ℕ) :=
  Realize Y r (fun M => Mᵀ=M) (X^p)
def SymArc (Y : Mat n n (ModT k N)) (r : ℕ) :=
  Realize Y r (fun M => Mᵀ=M) 0

variable {A : Mat m n (ModT k N)} {Y : Mat n n (ModT k N)}

theorem Realize.weaken {P : Mat m n k⟦X⟧ → Prop} (h : Realize A r P 0) (x : k⟦X⟧) :
    Realize A r P x := by
  obtain ⟨M,e,f,d⟩ := h
  exact ⟨M,e,f,fun I J => dvd_trans (dvd_zero _) (d I J)⟩

theorem Normal.arc_test (s : Normal a A) (h : Valid N r a) (hm : r<m) (hn : r<n) :
    Arc A r ↔ a r=N := by
  constructor
  · intro good
    by_contra ne
    obtain ⟨M,e,_,v⟩ := Realize.weaken good (X^(pref a (r+1)+1))
    have := s.upper h e hm hn (lt_of_le_of_ne (h.cap r) ne) v
    omega
  intro ar
  obtain ⟨M,e,v⟩ := s.ordinary h ar
  exact ⟨M,e,trivial,v⟩

theorem Normal.finite_test (s : Normal a A) (h : Valid N r a) (hm : r<m) (hn : r<n) :
    Lift A r p ↔ a r=N ∨ p≤pref a (r+1) := by
  constructor
  · rintro ⟨M,e,_,v⟩
    by_cases ar : a r=N
    · exact Or.inl ar
    exact Or.inr (s.upper h e hm hn (lt_of_le_of_ne (h.cap _) ar) v)
  rintro (ar|hp)
  · exact Realize.weaken ((s.arc_test h hm hn).mpr ar) _
  exact ⟨_,rep_cut A,trivial,s.lower h (rep_cut _) hp⟩

theorem Normal.symmetric_tests (s : Normal a Y) (h : Valid N r a) (hn : r<n)
    (sym : Yᵀ=Y) :
    (SymArc Y r ↔ Arc Y r) ∧ (∀ p,SymLift Y r p ↔ Lift Y r p) := by
  have arc : SymArc Y r ↔ Arc Y r := by
    constructor
    · rintro ⟨M,e,_,v⟩;exact ⟨M,e,trivial,v⟩
    intro ok
    exact s.symmetric h ((s.arc_test h hn hn).mp ok) sym
  refine ⟨arc,?_⟩
  intro p
  constructor
  · rintro ⟨M,e,_,v⟩;exact ⟨M,e,trivial,v⟩
  intro ok
  rcases (s.finite_test h hn hn).mp ok with ar|hp
  · exact Realize.weaken (arc.mpr ((s.arc_test h hn hn).mpr ar)) _
  exact ⟨_,rep_cut Y,rep_sym sym,s.lower h (rep_cut _) hp⟩

theorem two_readings (s : Normal a A) (h : Valid N r a) (hm : r<m) (hn : r<n) :
    let f := len N r a
    let g := len (N-1) r (chop (N-1) a)
    (Arc A r ↔ Pass N r f g) ∧ (∀ p,Lift A r p ↔ Pass N r f g ∨ p≤horizon N r f) := by
  dsimp only
  rw [adjacent h,show horizon N r (len N r a)=pref a (r+1) from h.recover]
  exact ⟨s.arc_test h hm hn,fun _ => s.finite_test h hm hn⟩

theorem sym_readings (s : Normal a Y) (h : Valid N r a) (hn : r<n) (sym : Yᵀ=Y) :
    let f := len N r a
    let g := len (N-1) r (chop (N-1) a)
    (SymArc Y r ↔ Pass N r f g) ∧
    (∀ p,SymLift Y r p ↔ Pass N r f g ∨ p≤horizon N r f) ∧
    (SymArc Y r ↔ f r=content N r a) := by
  obtain ⟨e,d⟩ := s.symmetric_tests h hn sym
  obtain ⟨test,fin⟩ := two_readings s h hn hn
  exact ⟨e.trans test,fun p => (d p).trans (fin p),
    e.trans ((s.arc_test h hn hn).trans h.detect.symm)⟩
end
end SmithJet.Sym
