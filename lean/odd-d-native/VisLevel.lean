import VisArrow
namespace DFour.Odd.Vis
noncomputable section
open PowerSeries Orders
variable {k : Type*} [Field k] {a b l n j : ℕ} {x y z u : k⟦X⟧}

def Test (n j : ℕ) (x y z u : k⟦X⟧) :=
  Silent (cut n x) (cut n y) (cut n z) (cut n u) (cut n (X^j))

theorem level (ox : DJet.Val x l) (oy : DJet.Val y b) (oz : DJet.Val z a)
    (hn : l<n) (hm : max a b ≤ j) (jl : j≤l) (bound : j≤a+b)
    (dz : y ∣ z*u) (du : X^j ∣ z*u)
    (start : X^(n+max a b) ∣ x^2-z*(y^2-z*u^2)) :
    Test n (a+b-j) x y z u ↔ X^(n+j) ∣ x^2-z*(y^2-z*u^2) := by
  let r := a+b-j
  have hr : r+j=a+b := by omega
  obtain ⟨A,hA⟩ := (scale oz x).mpr (ox.dvd.mpr (by omega))
  obtain ⟨B,hB⟩ := (scale oy x).mpr (ox.dvd.mpr (by omega))
  obtain ⟨D,hD⟩ := dz
  have zero : y ≠ 0 := by intro e;have := oy.dvd.mp (show X^(b+1)∣y by simp [e]);omega
  have link : B*u=D*A := by
    apply mul_left_cancel₀ zero;rw [←mul_assoc,←hB,←mul_assoc,←hD,hA];ring
  let Δ := y-A*B-D*u
  have hf : x^2-z*(y^2-z*u^2)= -(z*y*Δ) := by
    unfold Δ
    rw [sq,show x*x=z*A*(y*B) from congrArg₂ (·*·) hA hB]
    linear_combination z*u*hD
  rw [hf,dvd_neg] at start ⊢
  have left : X^n ∣ z*Δ := (cancel oy _ _).mp (by
    rw [←mul_assoc,mul_comm y z]
    exact dvd_trans (pow_dvd_pow _ (by omega)) start)
  have right : X^n ∣ y*Δ := (cancel oz _ _).mp (by
    rw [←mul_assoc]
    exact dvd_trans (pow_dvd_pow _ (by omega)) start)
  have t : X^(a+b) ∣ X^r*x := by
    rw [←hr,pow_add]
    exact mul_dvd_mul (dvd_refl _) (ox.dvd.mpr jl)
  have q : X^(a+b) ∣ X^r*(z*u) := by
    rw [←hr,pow_add]
    exact mul_dvd_mul (dvd_refl _) du
  have ta : y ∣ X^r*A := by
    rw [scale oy,←cancel oz,mul_left_comm,←hA];exact t
  have tb : z ∣ X^r*B := by
    rw [scale oz,←cancel oy,add_comm b,mul_left_comm,←hB];exact t
  have td : z ∣ X^r*D := by
    rw [scale oz,←cancel oy,add_comm b,mul_left_comm,←hD];exact q
  have tu : y ∣ X^r*u := by
    rw [scale oy,←cancel oz,mul_left_comm];exact q
  have eq := matrix (x:=cut n x) (z:=cut n z) (y:=cut n y) (t:=cut n (X^r))
    (u:=cut n u) (A:=cut n A) (B:=cut n B) (C:=cut n D)
    (by rw [←map_mul,hA]) (by rw [←map_mul,hB]) (by rw [←map_mul,←map_mul,hD])
    (by rw [←map_mul,←map_mul,link])
    (by rw [←map_mul,←map_sub,←map_mul,←map_sub,←map_mul,null_iff];exact left)
    (by rw [←map_mul,←map_sub,←map_mul,←map_sub,←map_mul,null_iff];exact right)
    (by rw [←map_mul];exact map_dvd _ ta)
    (by rw [←map_mul];exact map_dvd _ tu)
    (by rw [←map_mul];exact map_dvd _ tb)
    (by rw [←map_mul];exact map_dvd _ td)
    (through oz oy (by omega) (r:=r) (by omega))
  change Test n r x y z u ↔ _
  rw [Test,eq,←map_mul,←map_sub,←map_mul,←map_sub,←map_mul,null_iff]
  have c := cancel (oz.mul oy) Δ (n-r)
  have p := cancel (DJet.Val.power (k:=k) r) Δ (n-r)
  rw [show a+b+(n-r)=n+j by omega] at c
  rw [show r+(n-r)=n by omega] at p
  exact p.trans c.symm
end
end DFour.Odd.Vis
#print axioms DFour.Odd.Vis.level
