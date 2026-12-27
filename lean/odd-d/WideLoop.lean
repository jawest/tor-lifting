import ShiftSignal
namespace DFour.Odd.Wide
noncomputable section
open PowerSeries Orders Shift

variable {R : Type*} [CommRing R] {t A U a b k j L : R} {l q s : ℕ}

/-- P=t^l, S=t^q, h=t^s. l=(2r-2)q. -/
structure Data (t : R) (l q s : ℕ) (A U a b k j L : R) : Prop where
  unitA : IsUnit A
  unitU : IsUnit U
  mul : A*a=U*b
  tie : U^2-A*a^2=t^s*L
  u : a*b+t^s*k=U
  z : b^2+t^s*j=A
  jk : a*j=b*k
  digit : k*U=L

theorem data_of_tie (hA : IsUnit A) (hU : IsUnit U)
    (tie : U^2-A*a^2=t^s*L) (l q : ℕ) :
    ∃ b k j, Data t l q s A U a b k j L := by
  obtain ⟨v,hv⟩ := hU.exists_right_inv
  refine ⟨A*a*v,L*v,A*L*v^2,hA,hU,?_,tie,?_,?_,?_,?_⟩
  · linear_combination -A*a*hv
  · linear_combination -v*tie+U*hv
  · linear_combination -A*v^2*tie+A*(U*v+1)*hv
  · ring
  linear_combination L*hv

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
  apply Shift.normalize
  · unfold y z
    rw [show (P*S*U)^2-S^2*A*(P*a)^2=P*S^2*t^s*(P*L) by
      linear_combination P^2*S^2*h.tie,st,zero_mul]
  · unfold y z
    linear_combination -P*S^2*h.mul
  unfold y z
  apply sub_eq_zero.mp
  rw [show S^2*A*(P*S*U)-S*b*(S^2*A*(P*a))=P*S^2*t^s*(S*A*k) by
    linear_combination -P*S^3*A*h.u,st,zero_mul]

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

theorem observed_iff (d : Data t l q s A U a b k j L)
    (cmp : Computed t l q s A U a b k j) (big : q≤l) (v w : V R) :
    Observed t l q s A U a b v w ↔ Agree t q (mat 0 (-L) (-(t^s*A)) 0 v) w := by
  obtain ⟨_,_,_,_,rf,rt,rg⟩ := cmp
  have xx := (loop d.u d.z d.jk v 0).2.2
  rw [d.digit] at xx
  rw [←xx]
  constructor
  · rintro ⟨p,m,hf,ht,hg⟩
    exact chain_rel (moveG (chain_rel (moveT ((rf _ _).mp hf))
      (shorter ((rt _ _).mp ht) big))) ((rg _ _).mp hg)
  intro eq
  exact ⟨_,_,(rf _ _).mpr ⟨0,by rw [smul_zero,sub_self]⟩,
    (rt _ _).mpr ⟨0,by rw [smul_zero,sub_self]⟩,(rg _ _).mpr eq⟩


def Deep (t : R) (l q s : ℕ) (A U a b : R) (e : ℕ) :=
  ∀ v, ∃ w, Observed t l q s A U a b v (t^e • w)

theorem deep_iff (d : Data t l q s A U a b k j L)
    (cmp : Computed t l q s A U a b k j) (big : q≤l) {e : ℕ}
    (le : e≤q) (les : e≤s) :
    Deep t l q s A U a b e ↔ t^e ∣ L := by
  have rd := observed_iff d cmp big
  constructor
  · intro de
    obtain ⟨w,hw⟩ := de (0,1)
    obtain ⟨v,hv⟩ := shorter ((rd _ _).mp hw) le
    have p := congrArg Prod.fst hv
    simp [mat] at p
    exact ⟨-(v.1+w.1),by linear_combination -p⟩
  rintro ⟨u,eu⟩ v
  obtain ⟨p,ep⟩ := pow_dvd_pow t les
  refine ⟨(-u*v.2,-(p*A)*v.1),(rd _ _).mpr ⟨0,?_⟩⟩
  rw [smul_zero,sub_eq_zero,eu,ep];ext <;> simp [mat] <;> ring

theorem window {K : Type*} [Field K] {n : ℕ} {A U a L : K⟦X⟧}
    (hA : IsUnit A) (hU : IsUnit U) (tie : U^2-A*a^2=X^s*L)
    (hn : l+q+q+s=n) (big : q+q≤l) :
    ∃ b : ModT K n, cut n U*b=cut n (A*a) ∧
    (∃ k j, Computed (cut n X) l q s (cut n A) (cut n U) (cut n a) b k j) ∧
    (∀ v w, Observed (cut n X) l q s (cut n A) (cut n U) (cut n a) b v w ↔
      Agree (cut (k:=K) n X) q (mat 0 (-cut n L) (-cut n (X^s*A)) 0 v) w) ∧
    ∀ e≤min q s, Deep (cut n X) l q s (cut n A) (cut n U) (cut n a) b e ↔
      X^(s+e) ∣ U^2-A*a^2 := by
  have ht : cut n U^2-cut n A*(cut n a)^2=cut n X^s*cut n L := by
    simpa only [map_sub,map_pow,map_mul] using congrArg (cut n) tie
  obtain ⟨b,k,j,h⟩ := data_of_tie (hA.map (cut n)) (hU.map (cut n)) ht l q
  have R := evaluated_homology hn big h
  refine ⟨b,by rw [←h.mul,←map_mul],⟨k,j,R⟩,?_,?_⟩
  · intro v w;rw [map_mul,map_pow];exact observed_iff h R (by omega) v w
  intro e he
  rw [deep_iff h R (by omega) (by omega : e≤q) (by omega),tie,cancel (DJet.Val.power s)]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := (show Function.Surjective (cut (k:=K) n) from Ideal.Quotient.mk_surjective) v
    have dv : X^n ∣ L-X^e*u := by rw [←null_iff,map_sub,map_mul,map_pow,hv,sub_self]
    simpa using dvd_add (dvd_trans (pow_dvd_pow _ (by omega : e≤n)) dv) (dvd_mul_right _ u)
  intro d;rw [←map_pow];exact map_dvd _ d

end
end DFour.Odd.Wide
#print axioms DFour.Odd.Wide.data_of_tie
#print axioms DFour.Odd.Wide.evaluated
#print axioms DFour.Odd.Wide.evaluated_homology
#print axioms DFour.Odd.Wide.observed_iff
#print axioms DFour.Odd.Wide.deep_iff
#print axioms DFour.Odd.Wide.window
