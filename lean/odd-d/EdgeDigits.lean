import EdgeRead
namespace DFour.Odd.Edge
noncomputable section
open PowerSeries Orders Shift
variable {K : Type*} [Field K] {n m q e l a b : ℕ}
    {A U x y z : K⟦X⟧}

def ShowU (n i d e : ℕ) (y z u W : K⟦X⟧) :=
  Pairing (cut n X) i d (cut n y) (cut n z) (cut n u) (cut n (X^(e+e)*W))
def ShowZ (n d a : ℕ) (y z u W : K⟦X⟧) :=
  Scalar (cut n X) d (cut n y) (cut n z) (cut n u) (cut n (X^a*W))
def ShowA (n d a : ℕ) (y z u W : K⟦X⟧) :=
  Double (cut n X) d (cut n y) (cut n z) (cut n u) (cut n (X^(a-(d+d))*W))

theorem negative (big : q+q≤l) (hl : l=(m+m)*q)
    (hn : n+e=l+q+q) (eq : e<q) (hA : IsUnit A) (hU : IsUnit U) :
    let z := X^(q+q)*A
    let y := X^(l+q)*U
    Flat (cut n X) (q+q) (l+q) (l-e) (q-e) (cut n y) (cut n z) (cut n (z^m)) ∧
    (∀ W, ShowU n (l-e) (q-e) e y z (z^m) W ↔ X^(q-e) ∣ U-W) ∧
    (∀ W, ShowZ n (q-e) (q+q) y z (z^m) W ↔ X^(l-q) ∣ A-W) := by
  intro z y
  have az : DJet.Val z (q+q) := ⟨A,hA,rfl⟩
  have by' : DJet.Val y (l+q) := ⟨U,hU,rfl⟩
  have eu : z^m=X^l*A^m := by unfold z;rw [mul_pow,←pow_mul,show (q+q)*m=l by rw [hl];ring]
  have zu : X^n ∣ z*z^m := by
    apply dvd_trans (pow_dvd_pow _ (by omega : n≤q+q+l))
    rw [pow_add,eu]
    exact mul_dvd_mul (az.dvd.mpr le_rfl) (dvd_mul_right _ _)
  have ht := flat (i:=l-e) (d:=q-e) az by' (by omega) (by omega) (by omega) (by omega) zu
  refine ⟨ht,?_,?_⟩
  · have f0 : cut n y=(cut n X)^(l-e)*(cut n X)^(q-e)*cut n (X^(e+e)*U) := by
      unfold y;rw [←map_pow,←map_pow,←map_mul,←map_mul,←mul_assoc,←pow_add,←pow_add,
        show l-e+(q-e)+(e+e)=l+q by omega]
    have u0 : cut n (z^m)=(cut n X)^(l-e)*cut n (X^e*A^m) := by
      rw [eu,←map_pow,←map_mul,←mul_assoc,←pow_add,show l-e+e=l by omega]
    intro W
    rw [ShowU,pair_read (l:=q+e) ht f0 u0 (by omega) (by omega)
      (safe_pair (safe_pair (safe_cyclic (by omega)))) (safe_pair (safe_cyclic (by omega))),
      agreeV (by omega),←mul_sub,show q+e=e+e+(q-e) by omega,cancel (DJet.Val.power _)]
  intro W
  rw [ShowZ,scalar_read ht,agreeM (by omega)]
  unfold z
  rw [←mul_sub,show l+q=q+q+(l-q) by omega,cancel (DJet.Val.power _)]

theorem dominant (va : a<n) (vb : b<n) (hA : IsUnit A) (hU : IsUnit U)
    (ez : z=X^a*A) (ey : y=X^b*U) (lt : b+b<a*(m+m+1)) (ge : 2*n≤a+(b+b)) :
    Flat (cut n X) a b (n-a) (n-b) (cut n y) (cut n z) (cut n (z^m)) ∧
    ∀ W, ShowA n (n-b) a y z (z^m) W ↔ X^(n-a) ∣ A-W := by
  have az : DJet.Val z a := ⟨A,hA,ez⟩
  have by' : DJet.Val y b := ⟨U,hU,ey⟩
  have zu : X^n ∣ z*z^m := by
    have ar : a*(m+m+1)=a*m+a*m+a := by ring
    apply dvd_trans (pow_dvd_pow _ (by omega : n≤a+a*m))
    rw [pow_add,ez,mul_pow,←pow_mul]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
  have ht := flat (i:=n-a) (d:=n-b) az by' (by omega) (by omega) (by omega) (by omega) zu
  refine ⟨ht,?_⟩
  have f0 : cut n z=(cut n X)^(n-b+(n-b))*cut n (X^(a-(n-b+(n-b)))*A) := by
    rw [ez,←map_pow,←map_mul,←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]
  intro W
  rw [ShowA,double_read (l:=b+b-n) ht f0 (by omega)
    (safe_pair (safe_pair (safe_cyclic (by omega)))),agreeM (by omega),
    ←mul_sub,show b+b-n=a-(n-b+(n-b))+(n-a) by omega,cancel (DJet.Val.power _)]

end
end DFour.Odd.Edge
#print axioms DFour.Odd.Edge.negative
#print axioms DFour.Odd.Edge.dominant
