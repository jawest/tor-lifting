import PFAdjacent

/-! If even-size Tor cannot decide lifting then the observed list is very special. -/
namespace SmithJet.Pf
open Finset
variable {N r : ℕ} {a b : ℕ → ℕ}

theorem ambiguity (h : Valid N (r+1) a) (k : Valid N (r+1) b)
    (ha : a (r+1)=N) (hb : b (r+1)≠N)
    (eq : ∀ i≤r+1,len N (r+1) a i=len N (r+1) b i) :
    (∀ i<r,a i=0) ∧ a r+2≤N ∧ len N (r+1) a (r+1)=a r := by
  have jk := k.jet
  have pa := before h (Or.inr ha)
  have pb : pref (len N (r+1) b) (r+1)=pref a (r+1) := by
    rw [←pa]
    apply sum_congr rfl
    intro i hi
    exact (eq i (mem_range.mp hi).le).symm
  have ea : content N (r+1) a=len N (r+1) b (r+1) := (h.detect.mpr ha).symm.trans (eq _ le_rfl)
  have lb := k.last (le_refl (r+1))
  have bl := k.cap (r+1)
  have maxB : content N (r+1) b≤N := min_le_left _ _
  have lt : pref a (r+1)<N := by unfold content at ea;omega
  rw [show content N (r+1) a=pref a (r+1) from min_eq_right lt.le] at ea
  have bcap := aggregate k
  have bp : pref b (r+1)<N := by unfold content at bcap;omega
  have btotal : pref b (r+1+1)=pref b (r+1)+b (r+1) := sum_range_succ _ _
  have critical : pref b (r+1+1)-N=pref a (r+1) := by unfold content at lb;omega
  have cut : pref a (r+1)<b r := by
    by_contra! no
    have orig : pref (len N (r+1) b) (r+1)=pref b (r+1) := by
      apply sum_congr rfl
      intro i hi
      rw [k.first (mem_range.mp hi).le,critical]
      exact min_eq_left ((k.asc (Nat.le_of_lt_succ (mem_range.mp hi))).trans no)
    unfold content at lb;omega
  have eqr := eq r (by omega)
  rw [k.first (by omega : r≤r+1),critical,min_eq_right cut.le,
      h.first (by omega : r≤r+1)] at eqr
  have p : pref a (r+1)=pref a r+a r := sum_range_succ _ _
  have blt := k.asc (by omega : r≤r+1)
  refine ⟨?_,by omega,?_⟩
  · intro i hi
    have u : a i≤pref a r := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  rw [eq _ le_rfl];omega

theorem centered (k : Type) [Field k] {n : ℕ}
    (size : 2*(r+1+1)≤n) (hr : 0<r)
    (h : Valid N (r+1) a) (g : Valid N (r+1) b)
    (ha : 0<a 0) (hb : 0<b 0)
    (eq : ∀ i≤r+1,len N (r+1) a i=len N (r+1) b i) :
    Arc k N n (r+1) a ↔ Arc k N n (r+1) b := by
  rw [arc_test k size h,arc_test k size g,h.detect,g.detect]
  constructor
  · intro e
    by_contra ne
    have := (ambiguity h g e ne eq).1 0 hr
    omega
  intro e
  by_contra ne
  have := (ambiguity g h e ne (fun i l => (eq i l).symm)).1 0 hr
  omega
theorem centered_test (k : Type) [Field k] {n : ℕ}
    (size : 2*(r+1+1)≤n) (hr : 0<r) (h : Valid N (r+1) a) (ha : 0<a 0) :
    let f := listLen N (r+1) a
    Arc k N n (r+1) a ↔ 0<f (2*(r+1)) ∧ f (2*(r+1))=min N (priorSum (r+1) f) := by
  dsimp only
  rw [arc_test k size h,(paired _ _ _ _).1,read_sum]
  constructor
  · intro e
    refine ⟨?_,?_⟩
    · have eq := h.detect.mp e
      have p := h.asc (Nat.zero_le (r+1))
      have q : a 0≤pref a (r+1) := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos _))
      unfold content at e; omega
    rw [before h (Or.inr (h.detect.mp e))]; exact e
  rintro ⟨pos,test⟩
  by_cases large : N≤pref a (r+1)
  · rw [before h (Or.inl large)] at test; exact test
  by_cases cut : a r ≤ pref a (r+1+1)-N
  · have orig : pref (len N (r+1) a) (r+1)=pref a (r+1) := by
      apply sum_congr rfl
      intro i hi
      rw [h.first (mem_range.mp hi).le]
      exact min_eq_left ((h.asc (Nat.le_of_lt_succ (mem_range.mp hi))).trans cut)
    rw [orig] at test; exact test
  have l0 : 0<pref (len N (r+1) a) r ∨ pref a (r+1+1)=N := by
    have jj := h.jet
    have e0 := h.first (Nat.zero_le _)
    have gt : len N (r+1) a 0 ≤ pref (len N (r+1) a) r :=
      single_le_sum (f:=len N (r+1) a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hr)
    omega
  have s : pref a (r+1+1)=pref a (r+1)+a (r+1) := sum_range_succ _ _
  have q : pref (len N (r+1) a) (r+1)=pref (len N (r+1) a) r+len N (r+1) a r :=
    sum_range_succ _ _
  have b := h.first (show r≤r+1 by omega)
  have c := h.first (le_refl (r+1))
  have f := h.asc (show r≤r+1 by omega)
  have g := h.cap (r+1)
  have j := h.jet
  omega
end SmithJet.Pf
