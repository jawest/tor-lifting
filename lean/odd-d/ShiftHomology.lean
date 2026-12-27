import ShiftMatrices
namespace DFour.Odd.Shift
noncomputable section
open PowerSeries Orders

variable {R : Type*} [CommRing R] {t A U a b k j L : R} {l q s : ℕ}

/-- P=t^l, S=t^q, h=t^s. l=(2r-2)q. -/
structure Data (t : R) (l q s : ℕ) (A U a b k j L : R) : Prop where
  unitA : IsUnit A
  unitU : IsUnit U
  mul : A*a=U*b
  tie : U^2-A*a^2=(t^s)^2*L
  u : a*b+t^s*k=U
  z : b^2+t^s*j=A
  jk : a*j=b*k
  digit : k*U=t^s*L

theorem data_of_tie (hA : IsUnit A) (hU : IsUnit U)
    (tie : U^2-A*a^2=(t^s)^2*L) (l q : ℕ) :
    ∃ b k j, Data t l q s A U a b k j L := by
  obtain ⟨v,hv⟩ := hU.exists_right_inv
  refine ⟨A*a*v,t^s*L*v,A*t^s*L*v^2,hA,hU,?_,tie,?_,?_,?_,?_⟩
  · linear_combination -A*a*hv
  · linear_combination -v*tie+U*hv
  · linear_combination -A*v^2*tie+A*(U*v+1)*hv
  · ring
  linear_combination t^s*L*hv

theorem evaluated (h : Data t l q s A U a b k j L)
    (_big : q+q≤l) (stop : t^(l+q+q+s)=0) :
    let P := t^l
    let S := t^q
    let y := P*S*U
    let z := S^2*A
    di y z (P*a)=(diff z (0 : R →ₗ[R] R) : V R → V R) ∧
    dm y z (P*a)=(diff y (mat 0 (-(S*b)) (S*b) 0) : Four R → Four R) := by
  intro P S y z
  have st : P*S^2*t^s=0 := by
    unfold P S
    rw [sq,←pow_add,←pow_add,←pow_add,show l+(q+q)+s=l+q+q+s by omega,stop]
  apply normalize
  · unfold y z
    rw [show (P*S*U)^2-S^2*A*(P*a)^2=P*S^2*t^s*(P*t^s*L) by
      linear_combination P^2*S^2*h.tie,st,zero_mul]
  · unfold y z
    linear_combination -P*S^2*h.mul
  unfold y z
  apply sub_eq_zero.mp
  rw [show S^2*A*(P*S*U)-S*b*(S^2*A*(P*a))=P*S^2*t^s*(S*A*k) by
    linear_combination -P*S^3*A*h.u,st,zero_mul]

/-- The frames give every cycle and precisely identify its null relations.
On a given input, all three divided outputs are characterized by actual
boundary equations in the evaluated complexes. -/
def Computed (t : R) (l q s : ℕ) (A U a b k j : R) : Prop :=
  let P := t^l
  let S := t^q
  let H := t^s
  let y := P*S*U
  let z := S^2*A
  let u := P*a
  let I := iFrame P H
  let M := mFrame S b H
  (∀ v, di y z u v=0 ↔ ∃ x, I x=v) ∧
  (∀ v, dm y z u v=0 ↔ ∃ x, M x=v) ∧
  (∀ v, (∃ e, di y z u e=I v) ↔ ∃ w, v=t^(q+q) • w) ∧
  (∀ w, (∃ e, dm y z u e=M w) ↔ ∃ v, w=t^(l+q) • v) ∧
  (∀ v w, (∃ e, dm y z u e=rawF y u (I v)-P • M w) ↔ Agree t q (f a b H k v) w) ∧
  (∀ v w, (∃ e, dm y z u e=rawT z (M v)-S • M w) ↔ Agree t l (tau b H j v) w) ∧
  (∀ v w, (∃ e, di y z u e=rawG y u (M v)-S • I w) ↔ Agree t q (g a b H k v) w)

theorem evaluated_homology {K : Type*} [Field K] {n : ℕ}
    {A U a b k j L : ModT K n} (hn : l+q+q+s=n) (big : q+q≤l)
    (h : Data (cut n X) l q s A U a b k j L) :
    Computed (cut n X) l q s A U a b k j := by
  let t : ModT K n := cut n X
  have stop : t^(l+q+q+s)=0 := by
    rw [hn,show t=cut n X from rfl,←map_pow,null_iff]
  obtain ⟨hI,hM⟩ := evaluated h big stop
  have ip := ann_unit h.unitA (ann_cut (k:=K) (l:=q+q) (m:=l+s) (n:=n) (by omega))
    (ann_cut (by omega)) (0 : ModT K n →ₗ[ModT K n] ModT K n)
  have mp := ann_unit h.unitU
    (ann_pair (ann_cut (k:=K) (l:=l+q) (m:=q+s) (n:=n) (by omega)))
    (ann_pair (ann_cut (by omega))) (mat 0 (-(t^q*b)) (t^q*b) 0)
  rw [pow_add,pow_add] at ip mp
  change Presents (diff (t^q*t^q*A) _) (iFrame (t^l) (t^s)) t (q+q) at ip
  rw [←sq] at ip
  change Presents (diff (t^l*t^q*U) _) (mFrame (t^q) b (t^s)) t (l+q) at mp
  unfold Computed
  dsimp only
  rw [hI,hM]
  refine ⟨ip.cycles,mp.cycles,ip.boundary,mp.boundary,?_,?_,?_⟩
  · intro v w
    rw [(transport h.u h.z (t^l) (t^q) v w).1]
    exact read mp rfl (safe_pair (safe_pair (safe_cyclic (by omega)))) _ _
  · intro v w
    rw [(transport h.u h.z (t^l) (t^q) 0 v).2.2]
    exact read mp (Nat.add_comm q l) (safe_pair (safe_pair (safe_cyclic (by omega)))) _ _
  intro v w
  rw [(transport h.u h.z (t^l) (t^q) w v).2.1]
  exact read ip rfl (safe_pair (safe_cyclic (by omega))) _ _

end
end DFour.Odd.Shift
#print axioms DFour.Odd.Shift.data_of_tie
#print axioms DFour.Odd.Shift.evaluated
#print axioms DFour.Odd.Shift.evaluated_homology
