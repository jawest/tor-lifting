import BareM
namespace DFour.Odd.Bare
noncomputable section
open PowerSeries Orders Shift Wide
variable {R : Type*} [CommRing R] {t p : R} {N b : ℕ}

theorem abstract_layers (h : Depth t N p b) (valid : N≤b+b)
    (stop : t^N=0) (ann : Ann p (t^(N-b)) R)
    (a : Safe t (N-b) (b+b-N) (Four R)) :
    Presents (phi p) (t^(N-b) • (LinearMap.id : Four R →ₗ[R] Four R)) t (b+b-N) := by
  have bn := h.1
  have pp : p^2=0 := by
    obtain ⟨_,u,_,e⟩ := h
    have dv := pow_dvd_pow t valid
    rw [stop,zero_dvd_iff] at dv
    rw [e,mul_pow,←pow_mul,Nat.mul_two,dv,zero_mul]
  have rep := ann_pair (ann_pair ann)
  refine ⟨periodic pp,?_,?_⟩
  · intro x
    rw [cyc,rep]
    exact exists_congr fun _ => eq_comm
  intro v
  rw [bd]
  change (∃ w, t^(N-b) • v = p • w) ↔ ∃ w, v=t^(b+b-N) • w
  obtain ⟨_,u,hu,eu⟩ := h
  have e : p=t^(N-b)*(t^(b+b-N)*u) := by
    rw [←mul_assoc,←pow_add,show N-b+(b+b-N)=b by omega];exact eu
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨k,hk⟩ := a (v-t^(b+b-N) • u • w)
      (by rw [smul_sub,hw,e,mul_smul,mul_smul,sub_self])
    exact ⟨k+u • w,by rw [smul_add,←hk,sub_add_cancel]⟩
  rintro ⟨w,rfl⟩
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  exact ⟨r • w,by rw [e,mul_smul,mul_smul,←mul_smul u r,hr,one_smul]⟩

def Kills (t p : R) (i : ℕ) := ∀ v : hom1 (phi p), t^i • v=0

theorem abstract_exponent {F : Four R →ₗ[R] Four R} {d : ℕ}
    (h : Presents (phi p) F t d) (i : ℕ) (prec : t^d ∣ t^i → d ≤ i) :
    Kills t p i ↔ d ≤ i := by
  obtain ⟨E,_⟩ := quot_frame h
  have zero (v : Four R) :
      t^i • E ((layer t d (Four R)).mkQ v)=0 ↔ ∃ w, t^d • w=t^i • v := by
    rw [←map_smul,map_eq_zero_iff _ E.injective,←map_smul,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rfl
  constructor
  · intro kill
    obtain ⟨w,hw⟩ := (zero ((1,0),(0,0))).mp (kill _)
    have hv : t^d*w.1.1=t^i*1 := congrArg (fun v => v.1.1) hw
    rw [mul_one] at hv
    exact prec ⟨_,hv.symm⟩
  intro le v
  obtain ⟨w,rfl⟩ := E.surjective v
  obtain ⟨x,rfl⟩ := (layer t d (Four R)).mkQ_surjective w
  exact (zero x).mpr ⟨t^(i-d) • x,by
    have g := mul_smul (t^d) (t^(i-d)) x
    rw [←pow_add,Nat.add_sub_of_le le] at g;exact g.symm⟩


end
end DFour.Odd.Bare
namespace DFour.Odd.Bare
noncomputable section
open PowerSeries Orders Shift Wide
variable {K : Type*} [Field K] {N b : ℕ} {p : ModT K N}
theorem exponent (h : Depth (cut N X) N p b) (valid : N≤b+b) (i : ℕ) :
    Kills (cut N X) p i ↔ b+b-N ≤ i := by
  let t : ModT K N := cut N X
  have stop : t^N=0 := by rw [show t=cut N X from rfl,←map_pow,null_iff]
  have bn := h.1
  have ha : Safe t (N-b) (b+b-N) (Four (ModT K N)) :=
    safe_pair (safe_pair (safe_cyclic (by omega)))
  have hd : Depth t N (t^(b+b-N)) (b+b-N) := ⟨by omega,1,isUnit_one,(mul_one _).symm⟩
  exact abstract_exponent (abstract_layers h valid stop (dep_ann h) ha) i ((pow_exact hd _).mp)
end
end DFour.Odd.Bare
#print axioms DFour.Odd.Bare.abstract_layers
#print axioms DFour.Odd.Bare.abstract_exponent
#print axioms DFour.Odd.Bare.exponent
