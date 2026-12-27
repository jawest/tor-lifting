import DRNumbers

namespace SmithJet.Sym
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

def Pass (N r : ℕ) (f g : ℕ → ℕ) : Prop :=
  f r=N ∨ (pref f r<N ∧ g r≤f r)

def horizon (N r : ℕ) (f : ℕ → ℕ) := max (pref f (r+1)) (N+f r)

theorem adjacent (h : Valid N r a) :
    Pass N r (len N r a) (len (N-1) r (chop (N-1) a)) ↔ a r=N := by
  unfold Pass
  have hs := aggregate h
  have hj := jump h
  have he := h.detect
  have ht := h.last (le_refl r)
  have c : content N r a≤N := min_le_left _ _
  have := h.cap r
  by_cases hn : N=0
  · omega
  omega

end SmithJet.Sym
