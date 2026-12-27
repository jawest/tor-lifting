import D4Orders
namespace DFour.Odd
noncomputable section
open PowerSeries Orders

section
variable {R M P Q : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

def Agree (t : R) (l : ℕ) (x y : M) := ∃ h : M, x-y=t^l • h
def Safe (t : R) (d l : ℕ) (M : Type*) [AddCommGroup M] [Module R M] :=
  ∀ v : M, t^d • v=0 → ∃ h : M, v=t^l • h
def Allows (t : R) (d : ℕ) (f : M →ₗ[R] P) :=
  ∀ x : M, ∃ y : P, f x=t^d • y

theorem divided_independent {t : R} {d l : ℕ} {f : M →ₗ[R] P}
    (safe : Safe t d l P) (allow : Allows t d f)
    {x y : M} {u v : P} (hx : f x=t^d • u) (hy : f y=t^d • v)
    (same : Agree t l x y) : Agree t l u v := by
  obtain ⟨h,eq⟩ := same
  obtain ⟨w,p⟩ := allow h
  obtain ⟨a,ha⟩ := safe (u-v-t^l • w) (by
    rw [smul_sub,smul_sub,←hx,←hy,←map_sub,eq,map_smul,p,smul_comm,sub_self])
  exact ⟨a+w,by rw [smul_add,←ha,sub_add_cancel]⟩

theorem loop_independent {t : R} {d e h l : ℕ}
    {f : M →ₗ[R] P} {tau : P →ₗ[R] P} {g : P →ₗ[R] M}
    (sf : Safe t d l P) (st : Safe t e l P) (sg : Safe t h l M)
    (af : Allows t d f) (at' : Allows t e tau) (ag : Allows t h g)
    {x y j k : M} {u v U V : P}
    (fx : f x=t^d • u) (fy : f y=t^d • v)
    (tu : tau u=t^e • U) (tv : tau v=t^e • V)
    (gu : g U=t^h • j) (gv : g V=t^h • k) (same : Agree t l x y) : Agree t l j k :=
  divided_independent sg ag gu gv
    (divided_independent st at' tu tv (divided_independent sf af fx fy same))

theorem divided_transport {t : R} {d l : ℕ} {f : M →ₗ[R] P} {f' : M →ₗ[R] Q}
    (safe : Safe t d l Q) (allow : Allows t d f') (i : P →ₗ[R] Q)
    (comm : ∀ u, i (f u)=f' u)
    {x : M} {a : P} {b : Q} (ea : f x=t^d • a) (eb : f' x=t^d • b) :
    Agree t l (i a) b :=
  divided_independent safe allow (x:=x) (by rw [←comm,ea,map_smul]) eb
    ⟨0,by simp⟩

end

theorem safe_cyclic {k : Type*} [Field k] {b d l : ℕ} (safe : d+l≤b) :
    Safe (cut b (X:k⟦X⟧)) d l (ModT k b) := by
  intro x hx
  have surj : Function.Surjective (cut (k:=k) b) := Ideal.Quotient.mk_surjective
  obtain ⟨v,rfl⟩ := surj x
  rw [smul_eq_mul,←map_pow,←map_mul,null_iff] at hx
  obtain ⟨h,hh⟩ := (Orders.cancel (DJet.Val.power (k:=k) d) v l).mp
    (dvd_trans (pow_dvd_pow _ safe) hx)
  exact ⟨cut b h,by rw [hh,map_mul,map_pow,smul_eq_mul]⟩

end
end DFour.Odd


#print axioms DFour.Odd.divided_independent
#print axioms DFour.Odd.loop_independent
#print axioms DFour.Odd.divided_transport
#print axioms DFour.Odd.safe_cyclic
