import VisPivot
namespace DFour.Odd.Vis
noncomputable section
open Shift
variable {R : Type*} [CommRing R] {t A U W a b B D k j h : R} {q l i : ℕ}

def Relay (x y z u t : R) (l q i : ℕ) :=
  ∀ v, I x y z u v=0 → ∃ p r s,
    md x y z u p=0 ∧ md x y z u r=0 ∧ I x y z u s=0 ∧
    (∃ w, me x y z u w=rawF y u v-t^l • p) ∧
    (∃ w, me x y z u w=rawT z p-t^q • r) ∧
    (∃ w, II x y z u w=rawG y u r-t^q • (t^i • s))

theorem gg {v w : Four R} (ag : Agree t q v w) :
    Agree t q (gm a b B D h k v) (gm a b B D h k w) := by
  obtain ⟨p,hp⟩ := ag
  rw [sub_eq_iff_eq_add] at hp
  exact ⟨gm a b B D h k p,by rw [hp];ext <;> simp [gm] <;> ring⟩

theorem tt {v w : Four R} (ag : Agree t q v w) :
    Agree t q (tm b B h j v) (tm b B h j w) := by
  obtain ⟨p,hp⟩ := ag
  rw [sub_eq_iff_eq_add] at hp
  exact ⟨tm b B h j p,by rw [hp];ext <;> simp [tm] <;> ring⟩

theorem relay {x : R} (c : Laws A U W a b B D k j h) (ql : q≤l) (iq : i≤q)
    (iw : t^i ∣ W) (ih : t^i ∣ h) :
    let y := t^l*t^q*U
    let z := (t^q)^2*A
    let u := t^l*a
    let F := IF (t^l) h D
    let G := MF (t^q) h B b
    Pivot (I x y z u) (II x y z u) F t q q →
    Pivot (md x y z u) (me x y z u) G t l q →
    Pivot (md x y z u) (me x y z u) G t q l →
    (Relay x y z u t l q i ↔ t^i ∣ k*U) := by
  intro y z u F G pI pf pt
  have ms (s : V R) : t^i • F s=F (t^i • s) := by ext <;> simp [F,IF];ring
  constructor
  · intro test
    let v : V R := (0,1)
    obtain ⟨p,r,s,hp,hr,hs,f1,t1,g1⟩ := test (F v) ((pI.cyc _).mpr ⟨v,rfl⟩)
    obtain ⟨P,rfl⟩ := (pf.cyc _).mp hp
    obtain ⟨Q,rfl⟩ := (pf.cyc _).mp hr
    obtain ⟨S,rfl⟩ := (pI.cyc _).mp hs
    unfold y u F at f1
    unfold z G at t1
    unfold y u G at g1
    rw [(moved c (t^l) (t^q) v P).1] at f1
    rw [(moved c (t^l) (t^q) v P).2.2] at t1
    rw [ms,(moved c (t^l) (t^q) v Q).2.1] at g1
    have m := chain_rel (gg (a:=a) (b:=b) (B:=B) (D:=D) (h:=h) (k:=k)
      (chain_rel (tt (b:=b) (B:=B) (h:=h) (j:=j) ((pf.test _ _).mp f1))
        (shorter ((pt.test _ _).mp t1) ql))) ((pI.test _ _).mp g1)
    rw [moved_loop c] at m
    obtain ⟨w,hw⟩ := shorter m iq
    have e := congrArg Prod.fst hw
    simp [mat,v] at e
    exact ⟨-(S.1+w.1),by linear_combination -e⟩
  intro dk v hv
  obtain ⟨V0,rfl⟩ := (pI.cyc _).mp hv
  let P := fm a b B D h k V0
  let Q := tm b B h j P
  have ex : ∃ s : V R, gm a b B D h k Q=t^i • s := by
    unfold Q P
    rw [moved_loop c]
    obtain ⟨r,er⟩ := iw
    obtain ⟨s,es⟩ := ih
    obtain ⟨p,ep⟩ := dk
    exact ⟨mat r (-p) (-(s*A)) (-r) V0,by rw [er,es,ep];ext <;> simp [mat] <;> ring⟩
  obtain ⟨S,eS⟩ := ex
  refine ⟨G P,G Q,F S,(pf.cyc _).mpr ⟨P,rfl⟩,(pf.cyc _).mpr ⟨Q,rfl⟩,
    (pI.cyc _).mpr ⟨S,rfl⟩,?_,?_,?_⟩
  · unfold y u F
    rw [(moved c (t^l) (t^q) V0 P).1]
    exact (pf.test P P).mpr ⟨0,by rw [smul_zero,sub_self]⟩
  · unfold z G
    rw [(moved c (t^l) (t^q) V0 P).2.2]
    exact (pt.test Q Q).mpr ⟨0,by rw [smul_zero,sub_self]⟩
  rw [ms]
  unfold y u G
  rw [(moved c (t^l) (t^q) V0 Q).2.1,eS]
  exact (pI.test _ _).mpr ⟨0,by rw [smul_zero,sub_self]⟩
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.gg
#print axioms DFour.Odd.Vis.tt
#print axioms DFour.Odd.Vis.relay
