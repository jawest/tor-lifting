import WideImage
namespace DFour.Odd.Wide
noncomputable section
open PowerSeries Orders Shift
variable {K : Type*} [Field K] {n l q s i e : ℕ} {A U a D : K⟦X⟧}

def Capped (D : K⟦X⟧) (p i : ℕ) :=
  i≤p ∧ (DJet.Val D i ∨ i=p ∧ X^i ∣ D)

theorem cap_exists (f : K⟦X⟧) (p : ℕ) : ∃ i, Capped f p i := by
  by_cases h : X^p ∣ f
  · exact ⟨p,le_rfl,Or.inr ⟨rfl,h⟩⟩
  obtain ⟨j,hj,o⟩ := DJet.truncated h
  exact ⟨j,hj.le,Or.inl o⟩

theorem cap_test {p : ℕ} (c : Capped D p i) (le : e≤p) : X^e ∣ D ↔ e ≤ i := by
  rcases c.2 with h|⟨rfl,h⟩
  · exact h.dvd
  exact iff_of_true (dvd_trans (pow_dvd_pow _ le) h) le

theorem cap_mul {p d : ℕ} (c : Capped D p i) (le : n≤d+p) :
    X^n ∣ X^d*D ↔ n≤d+i := by
  by_cases h : n≤d
  · exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _) (by omega)
  have e := Orders.cancel (DJet.Val.power (k:=K) d) D (n-d)
  rw [Nat.add_sub_of_le (by omega)] at e
  rw [e,cap_test c (by omega)];omega

theorem cap_depth {p d : ℕ} (c : Capped D p i) (le : n≤d+p) (unit : IsUnit A) :
    Depth (cut n X) n (cut n (X^d*(A*D))) (min n (d+i)) := by
  rcases c.2 with h|⟨rfl,h⟩
  · obtain ⟨v,hv,eq⟩ := h
    exact dep_cut ⟨A*v,unit.mul hv,by rw [eq,pow_add];ring⟩ n
  rw [min_eq_left le,(null_iff (X^d*(A*D))).mpr (dvd_trans (pow_dvd_pow _ le)
      (by rw [pow_add];exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right h _)))]
  exact ⟨le_rfl,1,isUnit_one,by rw [mul_one,←map_pow,(null_iff _).mpr dvd_rfl]⟩

def EndTest (n l q : ℕ) (A U a : K⟦X⟧) :=
  Kill (cut n X) (cut n (X^(l+q)*U)) (cut n (X^(q+q)*A)) (cut n (X^l*a))

def ImageTest (n l q : ℕ) (A U a : K⟦X⟧) :=
  KillF (cut n X) (cut n (X^(l+q)*U)) (cut n (X^(q+q)*A)) (cut n (X^l*a))

theorem end_test (hn : l+q+q+s=n)
    (hA : IsUnit A) (hU : IsUnit U) (c : Capped (U^2-A*a^2) (q+s) i) (e : ℕ) :
    EndTest n l q A U a e ↔ l+q≤e ∨ 2*(l+q+q)+i≤n+e := by
  obtain ⟨v,hv⟩ := hU.exists_right_inv
  have iv : IsUnit v := isUnit_of_mul_eq_one v U (mul_comm v U |>.trans hv)
  let b := X^q*(A*a*v)
  let y := X^(l+q)*U
  let z := X^(q+q)*A
  let u := X^l*a
  let d := X^(l+q+q+q)*(A*v*(U^2-A*a^2))
  have b1 : y*b=z*u := by
    unfold y z b u
    simp only [pow_add]
    linear_combination X^l*X^q*X^q*A*a*hv
  have b2 : d=z*y-b*(z*u) := by
    unfold d y z b u
    simp only [pow_add]
    linear_combination X^l*X^q*X^q*X^q*A*U*hv
  have hy : Depth (cut n X) n (cut n y) (l+q) := by
    unfold y;rw [map_mul,map_pow];exact depthUnit (by omega) (hU.map _)
  have hd : Depth (cut n X) n (cut n d) (min n (l+q+q+q+i)) :=
    cap_depth c (by omega) (hA.mul iv)
  have E := endpoint (B:=cut n b) (z:=cut n z) (u:=cut n u)
    (by rw [←map_mul,←map_mul,b1])
    (by rw [←map_mul,←map_mul,←map_mul,←map_sub,b2]) hy hd e
  exact E.trans (by omega)

theorem image_test (hn : l+q+q+s=n) (big : q+q≤l)
    (hA : IsUnit A) (hU : IsUnit U) (ha : IsUnit a) (c : Capped (U^2-A*a^2) (q+s) i)
    (plate : s≤q+i) (e : ℕ) :
    ImageTest n l q A U a e ↔ q≤e ∧ q+s≤e+i := by
  obtain ⟨v,hv⟩ := hU.exists_right_inv
  have rel : cut n U*cut n (A*a*v)=cut n A*cut n a := by
    rw [←map_mul,←map_mul,show U*(A*a*v)=A*a by linear_combination A*a*hv]
  have eq (d : ℕ) (h : n≤d+(q+s)) :
      (cut n X)^d*(cut n U^2-cut n A*cut n a^2)=0 ↔ n≤d+i := by
    rw [←map_pow,←map_pow,←map_pow,←map_mul,←map_sub,←map_mul,null_iff,cap_mul c h]
  have test := image hn (hA.map (cut n)) (hU.map (cut n)) (ha.map (cut n)) rel
    ((eq _ (by omega)).mpr (by omega)) big e
  dsimp only at test
  unfold ImageTest
  simp only [map_mul,map_pow]
  exact test.trans (by rw [eq _ (by omega)];omega)

end
end DFour.Odd.Wide
#print axioms DFour.Odd.Wide.cap_exists
#print axioms DFour.Odd.Wide.cap_test
#print axioms DFour.Odd.Wide.cap_mul
#print axioms DFour.Odd.Wide.cap_depth
#print axioms DFour.Odd.Wide.end_test
#print axioms DFour.Odd.Wide.image_test
