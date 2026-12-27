import ShiftHomology
namespace DFour.Odd.Wide
noncomputable section
open PowerSeries Orders Shift
variable {R : Type*} [CommRing R] {t y d z u B : R}
  {K : Type*} [Field K] {n i j e : ℕ}

def Depth (t : R) (n : ℕ) (c : R) (i : ℕ) :=
  i≤n ∧ ∃ U : R, IsUnit U ∧ c=t^i*U

theorem depthUnit (hi : i≤n) (hu : IsUnit u) :
    Depth t n (t^i*u) i := ⟨hi,u,hu,rfl⟩

theorem dep_cut {f : K⟦X⟧} (val : DJet.Val f i) (n : ℕ) :
    Depth (cut n X) n (cut n f) (min n i) := by
  obtain ⟨U,hu,eq⟩ := val
  refine ⟨min_le_left _ _,cut n U,hu.map _,?_⟩
  rw [eq,map_mul,map_pow]
  rcases le_total i n with a|a
  · rw [min_eq_right a]
  rw [min_eq_left a,←map_pow,←map_pow,(null_iff _).mpr (pow_dvd_pow _ a),
      (null_iff (X^n)).mpr dvd_rfl]

theorem dep_dvd (h : Depth t n y i) (v : R) : y ∣ v ↔ t^i ∣ v := by
  obtain ⟨_,U,hu,rfl⟩ := h
  exact ⟨dvd_trans (dvd_mul_right _ _),dvd_trans (by
    simpa using mul_dvd_mul (dvd_refl (t^i)) (show U ∣ 1 from hu.dvd))⟩

theorem dep_ann {y : ModT K n} (h : Depth (cut n X) n y i) :
    Ann y ((cut n X)^(n-i)) (ModT K n) := by
  obtain ⟨hi,U,hu,rfl⟩ := h
  intro x
  rw [←ann_cut (k:=K) (l:=i) (n:=n) (Nat.add_sub_of_le hi) x]
  change _ * _ * x=0 ↔ _ * x=0
  rw [mul_right_comm,hu.mul_left_eq_zero]

theorem pow_exact {y : ModT K n} (h : Depth (cut n X) n y i) (e : ℕ) :
    y ∣ (cut (k:=K) n X)^e ↔ i≤e := by
  rw [dep_dvd h]
  refine ⟨?_,fun p => pow_dvd_pow _ p⟩
  rintro ⟨w,he⟩
  obtain ⟨W,rfl⟩ := (show Function.Surjective (cut (k:=K) n) from Ideal.Quotient.mk_surjective) w
  have dv : X^n ∣ (X:K⟦X⟧)^e-X^i*W := by rw [←null_iff,map_sub,map_mul,map_pow,map_pow,he,sub_self]
  exact (DJet.Val.power (k:=K) e).dvd.mp
    (by simpa using dvd_add (dvd_trans (pow_dvd_pow _ h.1) dv) (dvd_mul_right _ W))

theorem block_kill {y d : ModT K n} (hy : Depth (cut n X) n y i)
    (hd : Depth (cut n X) n d j) (e : ℕ) :
    (∀ x, y*x=0 → d ∣ (cut (k:=K) n X)^e*x) ↔ i+j≤n+e := by
  have an := dep_ann hy
  have le := hy.1
  constructor
  · intro h
    have g := h ((cut n X)^(n-i)) ((an _).mpr ⟨1,by simp⟩)
    rw [← pow_add,pow_exact hd] at g
    omega
  rintro ge x hx
  obtain ⟨w,rfl⟩ := (an x).mp hx
  rw [smul_eq_mul,←mul_assoc,←pow_add]
  exact dvd_mul_of_dvd_left ((pow_exact hd _).mpr (by omega)) _

/-- Pivot identity before reduction, both blocks occur twice. -/
theorem diagonal (b1 : y*B=z*u) (b2 : d=z*y-B*(z*u)) (v : Four R) :
    dm y z u (shear B v)=shear B ((d*v.2.1,d*v.2.2),(y*v.1.1,y*v.1.2)) := by
  rw [b2]
  ext <;> simp [dm,shear]
  · linear_combination v.1.2*b1
  · linear_combination -v.1.1*b1
  · linear_combination -v.2.2*b1
  linear_combination v.2.1*b1

def Kill (t y z u : R) (e : ℕ) :=
  ∀ v, dm y z u v=0 → ∃ w, dm y z u w=t^e • v

theorem endpoint {y z u d B : ModT K n}
    (b1 : y*B=z*u) (b2 : d=z*y-B*(z*u))
    (hy : Depth (cut n X) n y i) (hd : Depth (cut n X) n d j) (e : ℕ) :
    Kill (cut n X) y z u e ↔ i+j≤n+e := by
  let t : ModT K n := cut n X
  have lin (v : Four (ModT K n)) : t^e • shear B v=shear B (t^e • v) := by
    ext <;> simp [shear] <;> ring
  have inj : Function.Injective (shear B) :=
    Function.LeftInverse.injective (fun w => (shear_signs B 0 w).1 :
      Function.LeftInverse (shear (-B)) (shear B))
  have surj : Function.Surjective (shear B) := by
    intro v;exact ⟨shear (-B) v,by simpa using (shear_signs (-B) 0 v).1⟩
  have zero : shear B 0=0 := by ext <;> simp [shear]
  constructor
  · intro h
    apply (block_kill hy hd e).mp
    intro x hx
    obtain ⟨w,hw⟩ := h (shear B ((x,0),(0,0))) (by rw [diagonal b1 b2];simpa [hx] using zero)
    obtain ⟨w,rfl⟩ := surj w
    rw [diagonal b1 b2,lin] at hw
    exact ⟨w.2.1,(congrArg (fun v => v.1.1) (inj hw)).symm⟩
  intro ge x hx
  obtain ⟨x,rfl⟩ := surj x
  rw [diagonal b1 b2,←zero] at hx
  have eq := inj hx
  have bot := (block_kill hy hd e).mpr ge
  have top := (block_kill hd hy e).mpr (by omega)
  obtain ⟨a,ha⟩ := top x.2.1 (congrArg (fun v => v.1.1) eq)
  obtain ⟨b,hb⟩ := top x.2.2 (congrArg (fun v => v.1.2) eq)
  obtain ⟨c,hc⟩ := bot x.1.1 (congrArg (fun v => v.2.1) eq)
  obtain ⟨d',hd'⟩ := bot x.1.2 (congrArg (fun v => v.2.2) eq)
  refine ⟨shear B ((a,b),(c,d')),?_⟩
  rw [diagonal b1 b2,lin]
  exact congrArg (shear B) (Prod.ext (Prod.ext hc.symm hd'.symm) (Prod.ext ha.symm hb.symm))

end
end DFour.Odd.Wide
#print axioms DFour.Odd.Wide.depthUnit
#print axioms DFour.Odd.Wide.dep_cut
#print axioms DFour.Odd.Wide.dep_dvd
#print axioms DFour.Odd.Wide.dep_ann
#print axioms DFour.Odd.Wide.pow_exact
#print axioms DFour.Odd.Wide.block_kill
#print axioms DFour.Odd.Wide.diagonal
#print axioms DFour.Odd.Wide.endpoint
