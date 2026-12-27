import ShiftHomology
namespace DFour.Odd.Shift
noncomputable section
open PowerSeries Orders
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {D F : M →ₗ[R] M} {t : R} {l : ℕ}

abbrev boundaries (D : M →ₗ[R] M) :=
  (LinearMap.range D).comap (LinearMap.ker D).subtype
abbrev hom1 (D : M →ₗ[R] M) := (LinearMap.ker D) ⧸ boundaries D
abbrev layer (t : R) (l : ℕ) (M : Type*) [AddCommGroup M] [Module R M] :=
  LinearMap.range (t^l • (LinearMap.id : M →ₗ[R] M))

def classMap (h : Presents D F t l) : M →ₗ[R] hom1 D :=
  (boundaries D).mkQ.comp (F.codRestrict (LinearMap.ker D)
    (fun v => (h.cycles _).mpr ⟨v,rfl⟩))

theorem quot_frame (h : Presents D F t l) :
    ∃ E : (M ⧸ layer t l M) ≃ₗ[R] hom1 D, ∀ v, E ((layer t l M).mkQ v)=classMap h v := by
  have ker (v : M) : classMap h v=0 ↔ v ∈ layer t l M := by
    rw [classMap,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change (∃ x, D x=F v) ↔ ∃ w, t^l • w=v
    rw [h.boundary]
    exact exists_congr fun _ => eq_comm
  let f := (layer t l M).liftQ (classMap h) (fun v hv => (ker v).mpr hv)
  have eq (v : M) : f ((layer t l M).mkQ v)=classMap h v := rfl
  have inj : Function.Injective f := by
    intro u v e
    obtain ⟨w,hw⟩ := (layer t l M).mkQ_surjective (u-v)
    have H := congrArg f hw
    rw [eq,map_sub,e,sub_self,ker] at H
    apply sub_eq_zero.mp
    rwa [←hw,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have surj : Function.Surjective f := by
    intro u
    obtain ⟨v,rfl⟩ := (boundaries D).mkQ_surjective u
    obtain ⟨w,e⟩ := (h.cycles _).mp v.property
    refine ⟨(layer t l M).mkQ w,?_⟩
    rw [eq,classMap,LinearMap.comp_apply]
    exact congrArg (boundaries D).mkQ (Subtype.ext e)
  exact ⟨LinearEquiv.ofBijective f ⟨inj,surj⟩,eq⟩

theorem divide_on_quotient (h : Presents D F t l)
    {x : M} (hx : D x=0) (v : M) (r : R) :
    (∃ w, D w=x-r • F v) ↔
      (boundaries D).mkQ ⟨x,hx⟩=r • classMap h v := by
  rw [classMap,LinearMap.comp_apply,←map_smul (boundaries D).mkQ,←sub_eq_zero,←map_sub,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

theorem nil (c : R) (p : M →ₗ[R] M) (v : M × M) : diff c p (diff c p v)=0 := by
  simp [diff]

set_option maxHeartbeats 650000 in
theorem evaluated_quotients {K : Type*} [Field K] {n q s : ℕ}
    {A U a b k j L : ModT K n} (hn : l+q+q+s=n) (big : q+q≤l)
    (h : Data (cut n X) l q s A U a b k j L) :
    let t : ModT K n := cut n X
    let Y := t^l*t^q*U
    let Z := (t^q)^2*A
    let u := t^l*a
    ∃ D : V (ModT K n) →ₗ[ModT K n] V (ModT K n),
    ∃ E : Four (ModT K n) →ₗ[ModT K n] Four (ModT K n),
      (di Y Z u=D) ∧ (dm Y Z u=E) ∧
      Nonempty ((V (ModT K n) ⧸ layer t (q+q) (V (ModT K n))) ≃ₗ[ModT K n] hom1 D) ∧
      Nonempty ((Four (ModT K n) ⧸ layer t (l+q) (Four (ModT K n))) ≃ₗ[ModT K n] hom1 E) := by
  intro t Y Z u
  have stop : t^(l+q+q+s)=0 := by rw [hn,show t=cut n X from rfl,←map_pow,null_iff]
  obtain ⟨hI,hM⟩ := evaluated h big stop
  obtain ⟨ci,cm,bi,bm,_⟩ := evaluated_homology hn big h
  rw [hI] at ci bi
  rw [hM] at cm bm
  obtain ⟨i,_⟩ := quot_frame (D:=diff Z (0 : ModT K n →ₗ[ModT K n] ModT K n))
    (F:=iFrame (t^l) (t^s)) (t:=t) (l:=q+q) ⟨nil (M:=ModT K n) Z 0,ci,bi⟩
  obtain ⟨j',_⟩ := quot_frame (D:=diff Y (mat 0 (-(t^q*b)) (t^q*b) 0))
    (F:=mFrame (t^q) b (t^s)) (t:=t) (l:=l+q) ⟨nil (M:=V (ModT K n)) Y (mat 0 (-(t^q*b)) (t^q*b) 0),cm,bm⟩
  exact ⟨_,_,hI,hM,⟨i⟩,⟨j'⟩⟩

end
end DFour.Odd.Shift
#print axioms DFour.Odd.Shift.quot_frame
#print axioms DFour.Odd.Shift.divide_on_quotient
#print axioms DFour.Odd.Shift.nil
#print axioms DFour.Odd.Shift.evaluated_quotients
