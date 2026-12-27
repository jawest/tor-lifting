import WideEndpoint
namespace DFour.Odd.Wide
noncomputable section
open PowerSeries Orders Shift
variable {R : Type*} [CommRing R] {y z u B d : R}

def KillF (t y z u : R) (e : ℕ) :=
  ∀ v, di y z u v=0 → ∃ w, dm y z u w=t^e • rawF y u v

theorem testF (b1 : y*B=z*u) (b2 : 0=z*y-B*(z*u)) (e : ℕ) (t : R)
    (hz : y^2-z*u^2=0) :
    KillF t y z u e →
    y ∣ t^e*u ∧ t^e*(y-B*u)=0 := by
  intro h
  obtain ⟨w,hw⟩ := h (0,1) (by ext <;> simp [di,hz])
  have e1 := congrArg (fun v => v.1.1) hw
  have e2 := congrArg (fun v => v.2.2) hw
  simp [dm,rawF] at e1 e2
  constructor
  · exact ⟨w.1.2-B*w.2.1,by linear_combination -e2+w.2.1*b1⟩
  linear_combination e1+B*e2+w.2.1*b2-w.1.2*b1

theorem allF (b1 : y*B=z*u) (e : ℕ) (t : R)
    (hu : y ∣ t^e*u) (hv : t^e*(y-B*u)=0)
    (hp : ∀ p, z*p=0 → y ∣ t^e*p) (hz : z ∣ t^e*B) :
    KillF t y z u e := by
  intro v h
  have h0 : z*v.1=0 := congrArg Prod.snd h
  obtain ⟨p,hp⟩ := hp _ h0
  obtain ⟨w,hw⟩ := hu
  obtain ⟨r,hr⟩ := hz
  have he : B*(t^e*v.1)=0 := by rw [←mul_assoc,mul_comm B,hr,mul_right_comm,h0,zero_mul]
  refine ⟨((-p,w*v.2),(0,0)),?_⟩
  ext <;> simp [dm,rawF]
  · linear_combination -w*v.2*b1-B*v.2*hw-v.2*hv
  · linear_combination -p*b1-B*hp+he
  · linear_combination -hp
  linear_combination -v.2*hw

variable {K : Type*} [Field K] {n l q s e : ℕ} {A U a b : ModT K n}

theorem image (hn : l+q+q+s=n)
    (hA : IsUnit A) (hU : IsUnit U) (ha : IsUnit a)
    (rel : U*b=A*a)
    (plate : (cut (k:=K) n X)^(l+q+q+q)*(U^2-A*a^2)=0)
    (big : q+q≤l) (e : ℕ) :
    let t : ModT K n := cut n X
    KillF t (t^(l+q)*U) (t^(q+q)*A) (t^l*a) e ↔
      q≤e ∧ t^(l+q+e)*(U^2-A*a^2)=0 := by
  intro t
  let y := t^(l+q)*U
  let z := t^(q+q)*A
  let u := t^l*a
  let B := t^q*b
  have hy : Depth t n y (l+q) := depthUnit (by omega) hU
  have hz : Depth t n z (q+q) := depthUnit (by omega) hA
  have e1 : y*B=z*u := by
    unfold y B z u;rw [pow_add,pow_add];linear_combination t^l*t^q*t^q*rel
  have e2 : t^(l+q)*(U^2-A*a^2)=(y-B*u)*U := by
    unfold y B u;rw [pow_add];linear_combination t^l*t^q*a*rel
  have base : t^(q+q)*(y-B*u)=0 := by
    apply hU.mul_left_eq_zero.mp
    rw [mul_assoc,←e2,←mul_assoc,←pow_add,show q+q+(l+q)=l+q+q+q by omega];exact plate
  have bl : 0=z*y-B*(z*u) := by
    rw [show z*y-B*(z*u)=(t^(q+q)*(y-B*u))*A by unfold z;ring,base,zero_mul]
  have hi : y^2-z*u^2=0 := by
    obtain ⟨v,hv⟩ := pow_dvd_pow t (by omega : q+q≤l+q)
    have eq : y*(y-B*u)=0 := by
      rw [show y=t^(q+q)*v*U from by unfold y;rw [hv]] at base ⊢
      linear_combination v*U*base
    linear_combination eq+u*e1
  have iff : t^(l+q+e)*(U^2-A*a^2)=0 ↔ t^e*(y-B*u)=0 := by
    rw [pow_add _ (l+q),mul_comm _ (t^e),mul_assoc, e2,←mul_assoc,hU.mul_left_eq_zero]
  rw [iff]
  change KillF t y z u e ↔ _
  constructor
  · intro h
    obtain ⟨ht,he⟩ := testF e1 bl e t hi h
    unfold u at ht
    rw [←mul_assoc,←pow_add] at ht
    have p := (pow_exact hy (e+l)).mp (dvd_trans ht (by simpa using mul_dvd_mul (dvd_refl (t^(e+l))) (show a ∣ 1 from ha.dvd)))
    exact ⟨by omega,he⟩
  rintro ⟨p,he⟩
  apply allF e1 e t _ he ((block_kill hz hy e).mpr (by omega))
  · unfold B;rw [←mul_assoc,←pow_add];exact dvd_mul_of_dvd_left ((pow_exact hz _).mpr (by omega)) _
  unfold u;rw [←mul_assoc,←pow_add];exact dvd_mul_of_dvd_left ((pow_exact hy _).mpr (by omega)) _

end
end DFour.Odd.Wide
#print axioms DFour.Odd.Wide.testF
#print axioms DFour.Odd.Wide.allF
#print axioms DFour.Odd.Wide.image
