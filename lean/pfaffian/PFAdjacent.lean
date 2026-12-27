import PFFrame

namespace SmithJet.Pf
open Finset
variable {N r : ℕ} {a : ℕ → ℕ}

def chop (b : ℕ) (a : ℕ → ℕ) (i : ℕ) := min b (a i)

theorem cap_sum (a : ℕ → ℕ) (b r : ℕ) :
    min b (pref (chop b a) r)=min b (pref a r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold pref at *
    rw [sum_range_succ,sum_range_succ]
    unfold chop at *
    omega

theorem previous (h : Valid N r a) : Valid (N-1) r (chop (N-1) a) := by
  refine ⟨fun _ _ e => min_le_min_left _ (h.asc e),fun _ => min_le_left _ _,?_⟩
  have low := cap_sum a (N-1) (r+1)
  have := h.jet
  omega

theorem previous_content (N r : ℕ) (a : ℕ → ℕ) :
    content (N-1) r (chop (N-1) a)=min (N-1) (content N r a) := by
  unfold content
  rw [cap_sum]
  omega

/-- The critical length rises upon restriction exactly when both summands
in the compatibility inequality are below the cap. -/
theorem jump (h : Valid N r a) :
    len N r a r < len (N-1) r (chop (N-1) a) r ↔ a r<N ∧ content N r a<N := by
  rw [h.last le_rfl,(previous h).last le_rfl,previous_content,chop]
  have e := h.compat r
  have b : beta N r a r=content N r a := by simp [beta,skip,content,pick,pref]
  have c : content N r a≤N := min_le_left _ _
  have := h.cap r
  omega

theorem before (h : Valid N r a) (big : pref a r≥N ∨ a r=N) :
    pref (len N r a) r = pref a r := by
  unfold pref
  apply sum_congr rfl
  intro i hi
  rw [h.first (mem_range.mp hi).le]
  apply min_eq_left
  have ub : a i≤pref a r := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) hi
  have := h.asc (mem_range.mp hi).le
  have s : pref a (r+1)=pref a r+a r := sum_range_succ _ _
  omega

theorem aggregate (h : Valid N r a) :
    content N r a=N ↔ N≤pref (len N r a) r := by
  unfold content
  constructor
  · intro eq;rw [before h (Or.inl (by omega))];omega
  intro e
  have le : pref (len N r a) r ≤ pref a r := by
    apply sum_le_sum
    exact fun i hi => (h.first (mem_range.mp hi).le).trans_le (min_le_left _ _)
  omega

def priorSum (r : ℕ) (f : ℕ → ℕ) := pref (fun i => f (2*i)) r
def Pass (N r : ℕ) (f g : ℕ → ℕ) : Prop :=
  f (2*r)=N ∨ (priorSum r f<N ∧ g (2*r)≤f (2*r))

theorem read_sum (N r : ℕ) (a : ℕ → ℕ) :
    priorSum r (listLen N r a)=pref (len N r a) r :=
  congrArg (fun x => pref x r) (funext fun i => (paired N r a i).1)

theorem adjacent (h : Valid N r a) :
    Pass N r (listLen N r a) (listLen (N-1) r (chop (N-1) a)) ↔ a r=N := by
  rw [Pass,read_sum,(paired N r a r).1,(paired _ _ _ r).1]
  have hs := aggregate h
  have hj := jump h
  have he := h.detect
  have ht := h.last (le_refl r)
  have c : content N r a≤N := min_le_left _ _
  have := h.cap r
  by_cases hn : N=0
  · omega
  omega

theorem two_levels (k : Type) [Field k] {n : ℕ} (size : 2*(r+1)≤n) (h : Valid N r a) :
    let f := listLen N r a
    let g := listLen (N-1) r (chop (N-1) a)
    (Arc k N n r a ↔ Pass N r f g) ∧
    (∀ p,Lifts k N n r a p ↔ Pass N r f g ∨ p≤horizon N r f) := by
  dsimp only
  rw [adjacent h,←h.detect,horizon_eq]
  exact ⟨arc_test k size h,finite_test k size h⟩
end SmithJet.Pf
