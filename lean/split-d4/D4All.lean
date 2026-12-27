import D4Visible
import D4LabelCore

namespace DFour.Dispatch
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

/-- Length means least exponent annihilating the endpoint. -/
theorem zero_length (hx : X^n ∣ x) (ou : DJet.Val u a) (ov : DJet.Val v b)
    (ow : DJet.Val w c) (an : a≤n) :
    Boundary.Reads n x u (v*w) (min a (a+b+c-n)) := by
  intro m
  rw [(null_iff x).mpr hx,←map_zero (cut (k:=k) n)]
  by_cases ma : m<a
  · have t := endpoint (g:=v*w) ou (dvd_zero _) an (by omega : 0<m+1) (by omega)
    rw [Width,zero_pow (by decide : (2:ℕ)≠0),zero_sub,dvd_neg,←mul_assoc,
      ((ou.mul ov).mul ow).dvd,Nat.add_sub_cancel] at t
    exact ⟨fun h => by have := mt t.mpr (not_not.mpr h);omega,fun h => by
      by_contra bad;have := t.mp bad;omega⟩
  refine iff_of_true ?_ (by omega)
  intro t
  obtain ⟨q,hq⟩ := map_dvd (cut n) (pow_dvd_pow (X:k⟦X⟧) (by omega : a≤m))
  rw [hq,mul_comm _ q,mul_smul,cap ou n 0 (v*w) t,smul_zero]

theorem reconstruct (low : n≤a+b+c) :
    let d := a+b+c-n
    let A := min a d
    let B := min b d
    let C := min c d
    max (A+B+C) (n+max A (max B C))=a+b+c := by
  dsimp only
  omega

theorem early (hx : X^n ∣ x) (oy : DJet.Val y a) (oz : DJet.Val z b)
    (oh : DJet.Val (half y z) c) (an : a<n) (bn : b<n) (cn : c<n)
    (h : a+b+c<n+n) :
    ¬ Lifts n x y z ∧ ∀ j, Reaches n j x y z ↔ j≤a+b+c := by
  have test (j : ℕ) : Reaches n j x y z ↔ j≤a+b+c := by
    constructor
    · rintro ⟨q,Y,Z,dq,dY,dZ,jj⟩
      have dH : X^n ∣ half Y Z-half y z := by
        unfold half;rw [←mul_sub,add_sub_add_comm];exact dvd_mul_of_dvd_right (dvd_add dY dZ) _
      have hq : X^n ∣ q := by simpa using dvd_add dq hx
      have t : X^(min j (n+n)) ∣ Y*Z*half Y Z := by
        have x2 : X^(n+n) ∣ q^2 := by rw [pow_add,sq];exact mul_dvd_mul hq hq
        simpa [F] using dvd_sub (dvd_trans (pow_dvd_pow _ (min_le_right j (n+n))) x2)
          (dvd_trans (pow_dvd_pow _ (min_le_left j (n+n))) jj)
      rw [(((oy.close an dY).mul (oz.close bn dZ)).mul (oh.close cn dH)).dvd] at t
      omega
    intro t
    refine ⟨0,y,z,by simpa using hx,by simp,by simp,?_⟩
    rw [F,zero_pow (by decide : (2:ℕ)≠0),zero_sub,dvd_neg,((oy.mul oz).mul oh).dvd];exact t
  refine ⟨?_,test⟩
  rintro ⟨q,Y,Z,dq,dY,dZ,p⟩
  exact not_le.mpr h ((test (n+n)).mp ⟨q,Y,Z,dq,dY,dZ,by rw [p];apply dvd_zero⟩)

end
end DFour.Dispatch

namespace DFour.Dispatch
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

/-- A divided boundary column gives a lower bound on every arrow,
including arrows whose endpoints have different orders. -/
theorem image_floor (ox : DJet.Val x l) (ln : l≤n) (d : Gap n a l j (AllVisible.residual x u v w))
    (du : X^r ∣ u) (dv : X^r ∣ v) (ra : r≤a) (rj : r≤j)
    (kill : ImageTest n i x u v w) : r+r ≤ j+i := by
  by_contra bad
  obtain ⟨jl,ja,g,last⟩ := d
  obtain ⟨A,hA⟩ := ox.dvd.mpr (by omega : r≤l)
  obtain ⟨B,hB⟩ := du
  let G := x*A-v*w*B
  have eq : AllVisible.residual x u v w=X^r*G := by unfold G AllVisible.residual;rw [hA,hB];ring
  have ng : X^n ∣ G := (cancel (DJet.Val.power r) G n).mp (by
    rw [←eq];exact dvd_trans (pow_dvd_pow _ (by omega)) g)
  have p : cut n x * cut n A-cut n v * cut n w * cut n B=0 := by
    rw [←map_mul,←map_mul,←map_mul,←map_sub,null_iff];exact ng
  have cyc : d (cut n x) (cut n u) (cut n v*cut n w) (cut n A,cut n B)=0 := by
    apply Prod.ext
    · change cut n x*cut n A + -(cut n v*cut n w)*cut n B=0
      linear_combination p
    · change -cut n u*cut n A+cut n x*cut n B=0
      rw [hA,hB,map_mul,map_mul];ring
  rw [ImageTest,Invisible,killed] at kill
  obtain ⟨⟨P,Q⟩,e⟩ := kill _ cyc
  have surj : Function.Surjective (cut (k:=k) n) := Ideal.Quotient.mk_surjective
  obtain ⟨p₁,rfl⟩ := surj P
  obtain ⟨p₂,rfl⟩ := surj Q
  have b1 : X^n ∣ x*p₁+u*w*p₂-X^i*(w*B) := by
    have e1 : cut n x*cut n p₁+cut n u*cut n w*cut n p₂=
      cut n (X^i)*(0*cut n A+cut n w*cut n B) := congrArg Prod.fst e
    rw [←null_iff,map_sub,sub_eq_zero]
    simpa only [map_add,map_mul,zero_mul,zero_add] using e1
  have b2 : X^n ∣ v*p₁+x*p₂-X^i*A := by
    have e2 : cut n v*cut n p₁+cut n x*cut n p₂=
      cut n (X^i)*(1*cut n A+0*cut n B) := congrArg Prod.snd e
    rw [←null_iff,map_sub,sub_eq_zero]
    simpa only [map_add,map_mul,one_mul,zero_mul,add_zero] using e2
  have tx : X^r ∣ x := ⟨_,hA⟩
  have bound : X^(n+r) ∣ G*(X^i-X^r*p₂) := by
    rw [show G*(X^i-X^r*p₂)=
      v*(x*p₁+u*w*p₂-X^i*(w*B))-x*(v*p₁+x*p₂-X^i*A) by
        unfold G;rw [hA,hB];ring,add_comm n r,pow_add]
    exact dvd_sub (mul_dvd_mul dv b1) (mul_dvd_mul tx b2)
  have unit : DJet.Val (X^i-X^r*p₂) i := by
    apply (DJet.Val.power i).close (by omega : i<r)
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact dvd_mul_right _ _
  have target : X^(n+r-i) ∣ G := (cancel unit G _).mp (by
    rwa [Nat.add_sub_of_le (by omega),mul_comm])
  have dA : X^r ∣ X^i*A := by
    simpa using dvd_sub (dvd_add (dvd_mul_of_dvd_left dv p₁) (dvd_mul_of_dvd_left tx p₂))
      (dvd_trans (pow_dvd_pow _ (by omega : r≤n)) b2)
  have jl' : j<l := by
    have tt : X^(r+r) ∣ X^i*x := by
      rw [hA,mul_left_comm,pow_add];exact mul_dvd_mul (dvd_refl _) dA
    rw [((DJet.Val.power _).mul ox).dvd] at tt
    omega
  apply last jl' (by omega)
  rw [eq]
  apply dvd_trans (pow_dvd_pow _ (show n+(j+1)≤r+(n+r-i) by omega))
  rw [pow_add];exact mul_dvd_mul (dvd_refl _) target

end
end DFour.Dispatch

namespace DFour.Dispatch
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

def Len (X₀ U V W : ModT k n) (a : ℕ) :=
  ∀ j, Short X₀ U (V*W) (cut n (X^j)) ↔ a≤j

def Exponents (X₀ Y Z H : ModT k n) (a b c : ℕ) :=
  Len X₀ Y Z H a ∧ Len X₀ Z Y H b ∧ Len X₀ H Y Z c

def AnyKilled (X₀ Y Z H : ModT k n) (j : ℕ) :=
  Invisible X₀ Y Z H (cut n (X^j)) ∨ Invisible X₀ Y H Z (cut n (X^j)) ∨
    Invisible X₀ Z H Y (cut n (X^j))

def Seen (X₀ Y Z H : ModT k n) (r i s : ℕ) :=
  (∃ a b c, Exponents X₀ Y Z H a b c ∧ r=min a (min b c) ∧ s=max a (max b c)) ∧
  (∀ j, AnyKilled X₀ Y Z H j ↔ i≤j)

theorem len_iff :
    Len (cut n x) (cut n u) (cut n v) (cut n w) a ↔ Boundary.Reads n x u (v*w) a := by
  rw [Len,Boundary.Reads,map_mul]

theorem Len.unique {X₀ U V W : ModT k n} (t : Len X₀ U V W a) (s : Len X₀ U V W b) :
    a=b := le_antisymm ((t b).mp ((s b).mpr le_rfl)) ((s a).mp ((t a).mpr le_rfl))

theorem Len.flip {X₀ U V W : ModT k n} (h : Len X₀ U V W a) : Len X₀ U W V a := by
  unfold Len at *;rw [mul_comm W V];exact h

theorem measure (X₀ Y Z H : ModT k n) : ∃ r i s, Seen X₀ Y Z H r i s := by
  have t0 : cut (k:=k) n (X^n)=0 := (null_iff _).mpr (dvd_refl _)
  have len (U V W : ModT k n) : ∃ a, Len X₀ U V W a := by
    apply Deep.first (a:=n)
    · intro v;rw [t0];exact zero_smul (ModT k n) v
    intro j l jl h v
    obtain ⟨q,hq⟩ := map_dvd (cut n) (pow_dvd_pow (X:k⟦X⟧) jl)
    rw [hq,mul_comm _ q,mul_smul,h v,smul_zero]
  obtain ⟨a,p⟩ := len Y Z H
  obtain ⟨b,q⟩ := len Z Y H
  obtain ⟨c,t⟩ := len H Y Z
  have o {U V W : ModT k n} {j l : ℕ} (jl : j≤l)
      (h : Invisible X₀ U V W (cut n (X^j))) : Invisible X₀ U V W (cut n (X^l)) := by
    intro v
    obtain ⟨q,hq⟩ := map_dvd (cut n) (pow_dvd_pow (X:k⟦X⟧) jl)
    rw [hq,mul_comm _ q,mul_smul,h v,smul_zero]
  obtain ⟨i,e⟩ := Deep.first (AnyKilled X₀ Y Z H)
    (show AnyKilled X₀ Y Z H n from Or.inl (by intro v;rw [t0];exact zero_smul (ModT k n) (onH X₀ Y Z H v))) (by
      intro j l jl
      exact Or.imp (o jl) (Or.imp (o jl) (o jl)))
  exact ⟨_,i,_,⟨a,b,c,⟨p,q,t⟩,rfl,rfl⟩,e⟩

theorem selected (p : Pair (n+1) a b y z u v w)
    (d : Seen (cut n x) (cut n y) (cut n z) (cut n (half y z)) r i s)
    (t : Stats n x u v w j m l) (other : Boundary.Reads n x v (u*w) j) (jl : j≤l) :
    r=j ∧ s=l ∧ i≤m := by
  obtain ⟨⟨A,B,C,⟨ha,hb,hc⟩,er,es⟩,hit⟩ := d
  obtain ⟨h₁,h₂,h₃⟩ := t
  rw [←len_iff] at h₁ other h₃
  have q := (h₂ m).mpr le_rfl
  rcases p.labels with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [ha.unique h₁,hb.unique other,hc.unique h₃] at er es
    exact ⟨by omega,by omega,(hit m).mp (Or.inl q)⟩
  · rw [ha.unique h₁.flip,hb.unique h₃,hc.unique other] at er es
    exact ⟨by omega,by omega,(hit m).mp (Or.inr (Or.inl q))⟩
  · rw [ha.unique h₃,hb.unique h₁.flip,hc.unique other.flip] at er es
    exact ⟨by omega,by omega,(hit m).mp (Or.inr (Or.inr q))⟩

end
end DFour.Dispatch

namespace DFour.Dispatch
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

theorem read_all (p : Pair (n+1) a b y z u v w) (ox : DJet.Val x l) (ln : l≤n)
    (d : Gap n a l j (F x y z))
    (seen : Seen (cut n x) (cut n y) (cut n z) (cut n (half y z)) r i s) :
    r=min a j ∧ j+i=r+r ∧ min b j≤s ∧ s≤b ∧ s≤a+a := by
  have bn : b≤n := Nat.le_of_lt_succ p.bn
  have gap := d
  rw [p.eq] at gap
  obtain ⟨R,I,S,h⟩ := measured p.low p.high n x v
  obtain ⟨R',I',S',h'⟩ := measured p.tie p.high n x u
  obtain ⟨er,ei⟩ := read_depth ox p.low p.tie p.high p.ab ln bn h gap
  have gap' : Gap n a l j (AllVisible.residual x v u w) := by
    rw [AllVisible.residual,mul_comm v u];exact gap
  have er' := (read_depth ox p.tie p.low p.high p.ab ln bn h' gap').1
  have ls := high_floor ox p.low p.tie p.high ln h gap
  obtain ⟨_,_,sb,sa⟩ := limits p.low p.tie p.high h
  have ab := p.ab
  rw [show R'=R by omega] at h'
  obtain ⟨e₁,e₂,e₃⟩ := selected p seen h h'.1 (by omega)
  refine ⟨e₁.trans er,?_,by omega,by omega,by omega⟩
  have bound : r+r ≤ j+i := by
    have h0 := (seen.2 i).mpr le_rfl
    have dy := dvd_trans (pow_dvd_pow _ (by omega : r≤a)) p.bounds.1
    have dz := dvd_trans (pow_dvd_pow _ (by omega : r≤a)) p.bounds.2
    have dh : X^r ∣ half y z := dvd_mul_of_dvd_right (dvd_add dy dz) _
    rcases h0 with t|t|t
    · exact image_floor (w:=half y z) ox ln d dy dz (by omega) (by omega) t
    · have dg : Gap n a l j (AllVisible.residual x y (half y z) z) := by
        rw [AllVisible.residual,mul_right_comm y];exact d
      exact image_floor ox ln dg dy dh (by omega) (by omega) t
    · have dg : Gap n a l j (AllVisible.residual x z (half y z) y) := by
        rw [AllVisible.residual,mul_comm _ y,←mul_assoc];exact d
      exact image_floor ox ln dg dz dh (by omega) (by omega) t
  omega

/-- When the measured depth is below n, a single bit of ambient
information, simultaneous centering, suffices. -/
def Center (Y Z : ModT k n) := cut n ((X:k⟦X⟧)^1) ∣ Y ∧ cut n ((X:k⟦X⟧)^1) ∣ Z

theorem center_iff (p : Pair (n+1) a b y z u v w) (hn : 0<n) :
    Center (cut n y) (cut n z) ↔ 0<a := by
  rw [Center,
      mod_div (DJet.Val.power 1) hn,mod_div (DJet.Val.power 1) hn]
  constructor
  · rintro ⟨dy,dz⟩
    apply p.low.dvd.mp
    rcases p.labels with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> assumption
  intro pos
  exact ⟨dvd_trans (pow_dvd_pow _ pos) p.bounds.1,dvd_trans (pow_dvd_pow _ pos) p.bounds.2⟩

end
end DFour.Dispatch

namespace DFour.Dispatch
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

open Profile
def edge (U V W : ModT k n) (p : V*W=0) (q : U*W=0) :
    H 0 U 0 →ₗ[ModT k n] H 0 V 0 :=
  (ident (same_span q rfl (dvd_refl _) (dvd_refl _))).comp
    ((onH 0 U V W).comp (ident (same_span rfl p (dvd_refl _) (dvd_refl _))))

def Digit (a b d : ℕ) (U V W : ModT k n) (c : k) :=
  ∃ (p : V*W=0) (q : U*W=0) (P : k⟦X⟧),
    Label.Reads a b d P (edge U V W p q) (edge V U W q p) ∧ c=constantCoeff k P

theorem digit_iff {d : ℕ} {W : k⟦X⟧} (ou : DJet.Val u a) (ov : DJet.Val v b)
    (ow : DJet.Val w c) (an : a<n) (bn : b<n) (cn : c<n)
    (sum : a+b+c=2*n+d) (eq : w=X^c*W) (t : k) :
    Digit a b d (cut n u) (cut n v) (cut n w) t ↔ t=constantCoeff k W := by
  constructor
  · rintro ⟨p,q,P,h,rfl⟩
    have g := (Label.recover ou ov an bn cn sum eq p q P).mp h
    have h0 := X_pow_dvd_iff.mp g 0 (by omega)
    rw [coeff_zero_eq_constantCoeff_apply,map_sub,sub_eq_zero] at h0
    exact h0.symm
  intro e
  have p : cut n v*cut n w=0 := by rw [←map_mul,null_iff,(ov.mul ow).dvd];omega
  have q : cut n u*cut n w=0 := by rw [←map_mul,null_iff,(ou.mul ow).dvd];omega
  exact ⟨p,q,W,(Label.recover ou ov an bn cn sum eq p q W).mpr (by simp),e⟩

def ResidueOK (Y Z H : ModT k n) (a b c d : ℕ) :=
  ∃ t₁ t₂ t₃, Digit b c d Z H Y t₁ ∧ Digit a c d Y H Z t₂ ∧ Digit a b d Y Z H t₃ ∧
    Fits d (t₁*t₂*t₃)

theorem residue_ok {d : ℕ} {U V W : k⟦X⟧} (ou : DJet.Val u a) (ov : DJet.Val v b)
    (ow : DJet.Val w c) (an : a<n) (bn : b<n) (cn : c<n)
    (sum : a+b+c=2*n+d) (e₁ : u=X^a*U) (e₂ : v=X^b*V) (e₃ : w=X^c*W) :
    ResidueOK (cut n u) (cut n v) (cut n w) a b c d ↔ Fits d (constantCoeff k (U*V*W)) := by
  unfold ResidueOK
  simp only [digit_iff ov ow ou bn cn an (show b+c+a=2*n+d by omega) e₁,
    digit_iff ou ow ov an cn bn (show a+c+b=2*n+d by omega) e₂,
    digit_iff ou ov ow an bn cn sum e₃,map_mul]
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,h⟩;exact h
  exact fun h => ⟨_,_,_,rfl,rfl,rfl,h⟩

end
end DFour.Dispatch

namespace DFour.Dispatch
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

def SquareCase (X₀ Y Z H : ModT k n) :=
  ∃ A B C, Exponents X₀ Y Z H A B C ∧ ResidueOK Y Z H A B C (A+B+C-2*n)

def Accept (X₀ Y Z H : ModT k n) (r i s : ℕ) :=
  if r+r-i<n then ¬Center Y Z ∨ (0<r ∧ s+i+i=r+r) else s=n ∨ SquareCase X₀ Y Z H

def Last (n r i s : ℕ) := if r+r-i<n then n+(r+r-i) else r+r+s

def Answer (n : ℕ) (x y z : k⟦X⟧) (P : Prop) (L : ℕ) :=
  (Lifts n x y z ↔ P) ∧ ∀ j, Reaches n j x y z ↔ j≤L ∨ P

theorem transfer {x' y' z' : k⟦X⟧} {P : Prop} {L : ℕ}
    (hx : cut n x=cut n x') (hy : cut n y=cut n y') (hz : cut n z=cut n z')
    (a : Answer n x' y' z' P L) : Answer n x y z P L := by
  have fix {x x' : k⟦X⟧} (eq : cut n x=cut n x') (t : k⟦X⟧) :
      X^n ∣ t-x ↔ X^n ∣ t-x' := by rw [←null_iff,map_sub,eq,←map_sub,null_iff]
  simpa only [Answer,Lifts,Reaches,fix hx,fix hy,fix hz] using a

theorem exps_zero (hx : X^n ∣ x) (oy : DJet.Val y a) (oz : DJet.Val z b)
    (oh : DJet.Val (half y z) c) (an : a≤n) (bn : b≤n) (cn : c≤n)
    (sum : 2*n≤a+b+c) :
    Exponents (cut n x) (cut n y) (cut n z) (cut n (half y z)) a b c := by
  have u := zero_length hx oy oz oh an
  have v := zero_length hx oz oy oh bn
  have w := zero_length hx oh oy oz cn
  rw [min_eq_left (by omega : a≤a+b+c-n)] at u
  rw [min_eq_left (by omega : b≤b+a+c-n)] at v
  rw [min_eq_left (by omega : c≤c+a+b-n)] at w
  exact ⟨len_iff.mpr u,len_iff.mpr v,len_iff.mpr w⟩

variable [NeZero (2:k)]

theorem square_answer (hx : X^n ∣ x) (oy : DJet.Val y a) (oz : DJet.Val z b)
    (oh : DJet.Val (half y z) c) (an : a<n) (bn : b<n) (cn : c<n)
    (sum : 2*n≤a+b+c) :
    Answer n x y z (SquareCase (cut n x) (cut n y) (cut n z) (cut n (half y z))) (a+b+c) := by
  have ex := exps_zero hx oy oz oh an.le bn.le cn.le sum
  apply transfer (x':=0) (y':=y) (z':=z) (by rw [map_zero,null_iff];exact hx) rfl rfl
  obtain ⟨U,iU,eU⟩ := oy
  obtain ⟨V,iV,eV⟩ := oz
  obtain ⟨W,iW,eW⟩ := oh
  let d := a+b+c-2*n
  have hh : a+b+c=2*n+d := by unfold d;omega
  have nu : constantCoeff k (U*V*W) ≠ 0 := by
    rw [←isUnit_iff_ne_zero,←isUnit_iff_constantCoeff]
    exact (iU.mul iV).mul iW
  have sar : SquareCase (cut n x) (cut n y) (cut n z) (cut n (half y z)) ↔
      Profile.Fits d (constantCoeff k (U*V*W)) := by
    have q := residue_ok (a:=a) (b:=b) (c:=c) ⟨U,iU,eU⟩ ⟨V,iV,eV⟩ ⟨W,iW,eW⟩
      an bn cn hh eU eV eW
    constructor
    · rintro ⟨A,B,C,⟨h1,h2,h3⟩,p⟩
      rw [h1.unique ex.1,h2.unique ex.2.1,h3.unique ex.2.2] at p
      exact q.mp p
    exact fun h => ⟨a,b,c,ex,q.mpr h⟩
  obtain ⟨first,arc⟩ := Profile.lift_rule an bn cn hh eU eV eW nu
  rw [←hh] at first
  rw [sar]
  refine ⟨arc,?_⟩
  intro j
  constructor
  · rintro ⟨X',Y,Z,i,j',k',h⟩
    by_cases t : j≤a+b+c
    · exact Or.inl t
    exact Or.inr (first.mp ⟨X',Y,Z,i,j',k',dvd_trans (pow_dvd_pow _ (by omega)) h⟩)
  rintro (lo|ok)
  · refine ⟨0,y,z,by simp,by simp,by simp,?_⟩
    rw [F,zero_pow (by decide : (2:ℕ)≠0),zero_sub,dvd_neg,eW,eU,eV]
    apply dvd_trans (pow_dvd_pow _ lo)
    rw [pow_add,pow_add];exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)) (dvd_mul_right _ _)
  obtain ⟨X',Y,Z,i,j',k',h⟩ := arc.mpr ok
  exact ⟨X',Y,Z,i,j',k',by rw [h];apply dvd_zero⟩

end
end DFour.Dispatch

namespace DFour.Dispatch
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

theorem outside (p : Pair (n+1) a b y z u v w) (bn : b=n) :
    Boundary.Label n y z w u v := by
  refine ⟨p.high.dvd.mpr bn.ge,?_⟩
  rcases p.labels with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩
  · exact Or.inr (Or.inr ⟨g,e,f⟩)
  · exact Or.inl ⟨g,e,f⟩
  exact Or.inr (Or.inl ⟨g,e,f⟩)

variable [NeZero (2:k)]

theorem low_result (p : Pair (n+1) a b y z u v w) (ox : DJet.Val x l) (ln : l≤n)
    (hn : 0<n) (gap : Gap n a l j (F x y z)) (jn : j<n)
    (seen : Seen (cut n x) (cut n y) (cut n z) (cut n (half y z)) r i s) :
    Answer n x y z (Accept (cut n x) (cut n y) (cut n z) (cut n (half y z)) r i s)
      (Last n r i s) := by
  obtain ⟨er,ei,ls,sb,sa⟩ := read_all p ox ln gap seen
  rw [Accept,Last,show r+r-i=j by omega,if_pos jn,if_pos jn,center_iff p hn]
  obtain ⟨jl,ja,g,last⟩ := gap
  have ab := p.ab
  have bn : b≤n := Nat.le_of_lt_succ p.bn
  have val (ne : l+l≠a+a+b) : n+j≤min (l+l) (a+a+b) := by
    rw [p.eq] at g
    exact (mismatch ox ((p.low.mul p.tie).mul p.high) ne).dvd.mp g
  by_cases good : j=min l (a+a)
  · have o : l+l=a+a+b ∨ (l+l≥n+j ∧ b=n ∧ j=a+a) := by
      by_cases e : l+l=a+a+b
      · exact Or.inl e
      have := val e
      omega
    have rule : ¬0<a ∨ (0<r ∧ s+i+i=r+r) := by omega
    have arc : Lifts n x y z := by
      by_cases t : b=n
      · exact (Boundary.profile (outside p t) (Boundary.visible ox ln)
          (Boundary.visible p.low (ab.trans bn))).2.2.2.1.mpr (by omega)
      have p' : Pair n a b y z u v w := ⟨p.low,p.tie,p.high,ab,by omega,p.labels⟩
      rw [good] at g
      exact repair p' ox (by omega) g
    refine ⟨iff_of_true arc rule,fun m => iff_of_true ?_ (Or.inr rule)⟩
    obtain ⟨q,Y,Z,hx,hy,hz,h⟩ := arc
    exact ⟨q,Y,Z,hx,hy,hz,by rw [h];apply dvd_zero⟩
  have bound : j+j<a+a+b := by
    by_contra bad
    have := val (by omega)
    omega
  have rule : ¬(¬0<a ∨ (0<r ∧ s+i+i=r+r)) := by omega
  have stop : ¬ Reaches n (n+(j+1)) x y z := by
    rintro ⟨q,Y,Z,hx,hy,hz,h⟩
    have t := changeF (ox.dvd.mpr (by omega : j+1≤l)) p.bounds.1 p.bounds.2
      (by omega) (by omega) (by omega) hx hy hz
    apply last (by omega) (by omega)
    simpa using dvd_sub h t
  refine ⟨iff_of_false ?_ rule,?_⟩
  · rintro ⟨q,Y,Z,hx,hy,hz,h⟩
    exact stop ⟨q,Y,Z,hx,hy,hz,by rw [h];apply dvd_zero⟩
  intro m
  rw [or_iff_left rule]
  constructor
  · rintro ⟨q,Y,Z,hx,hy,hz,h⟩
    by_contra bad
    exact stop ⟨q,Y,Z,hx,hy,hz,dvd_trans (pow_dvd_pow _ (by omega)) h⟩
  exact fun hm => ⟨x,y,z,by simp,by simp,by simp,dvd_trans (pow_dvd_pow _ hm) g⟩

end
end DFour.Dispatch

namespace DFour.Dispatch
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

variable [NeZero (2:k)]

theorem bounded (hn : 0<n) (ox : DJet.Val x l) (oy : DJet.Val y a) (oz : DJet.Val z b)
    (oh : DJet.Val (half y z) c) (ln : l≤n) (an : a≤n) (bn : b≤n) (cn : c≤n)
    (jet : X^n ∣ F x y z)
    (seen : Seen (cut n x) (cut n y) (cut n z) (cut n (half y z)) r i s) :
    Answer n x y z (Accept (cut n x) (cut n y) (cut n z) (cut n (half y z)) r i s)
      (Last n r i s) := by
  obtain ⟨u,v,w,p⟩ := choose_pair oy oz oh (by omega : a<n+1) (by omega) (by omega)
  obtain ⟨j,gap⟩ := exists_gap (min a b) l jet
  by_cases jn : j<n
  · exact low_result p ox ln hn gap jn seen
  obtain ⟨er,ei,ls,sb,sa⟩ := read_all p ox ln gap seen
  obtain ⟨jl,ja,g,_⟩ := gap
  have hx := ox.dvd.mpr (by omega : n≤l)
  have sum : 2*n≤a+b+c := by
    have x2 : X^(n+j) ∣ x^2 := by rw [sq,(ox.mul ox).dvd];omega
    have prod : X^(n+j) ∣ y*z*half y z := by simpa [F] using dvd_sub x2 g
    rw [((oy.mul oz).mul oh).dvd] at prod
    omega
  have nd : ¬ r+r-i<n := by omega
  rw [Accept,Last,if_neg nd,if_neg nd]
  by_cases high : s=n
  · have arc := Boundary.invisible_x (outside p (by omega)) hx
    refine ⟨iff_of_true arc (Or.inl high),fun m => iff_of_true ?_ (Or.inr (Or.inl high))⟩
    obtain ⟨q,Y,Z,X1,Y1,Z1,h⟩ := arc
    exact ⟨q,Y,Z,X1,Y1,Z1,by rw [h];apply dvd_zero⟩
  rw [or_iff_right high]
  have prod : y*z*half y z = u*v*w := by
    have eq := p.eq x
    unfold F AllVisible.residual at eq
    exact sub_right_inj.mp eq
  have cnt := ((oy.mul oz).mul oh).unique (show DJet.Val (y*z*half y z)
      (min a b+min a b+max a (max b c)) by rw [prod];exact (p.low.mul p.tie).mul p.high)
  rw [show r+r+s=a+b+c by omega]
  exact square_answer hx oy oz oh (by omega) (by omega) (by omega) sum

end
end DFour.Dispatch

namespace DFour.Dispatch
noncomputable section
open PowerSeries Orders AllVisible
variable {k : Type*} [Field k] {n a b c j m l r s i : ℕ} {x y z u v w : k⟦X⟧}

variable [NeZero (2:k)]

theorem replace_pair (n : ℕ) (y z : k⟦X⟧) :
    ∃ Y Z a b c, cut n y=cut n Y ∧ cut n z=cut n Z ∧
      DJet.Val Y a ∧ DJet.Val Z b ∧ DJet.Val (half Y Z) c ∧ a≤n ∧ b≤n ∧ c≤n := by
  obtain ⟨a,Y,oy,an,ey⟩ := Boundary.exists_ord n y
  obtain ⟨b,Z,oz,bn,ez⟩ := Boundary.exists_ord n z
  by_cases d : X^n ∣ half Y Z
  · have eq := (null_iff _).mpr (Boundary.half_dvd.mp d)
    rw [map_add] at eq
    by_cases aa : a=n
    · have zero := (null_iff _).mpr (oy.dvd.mpr aa.ge)
      rw [zero,zero_add] at eq
      exact ⟨Y,Y,a,a,a,ey,ez.trans (eq.trans zero.symm),oy,oy,by rw [diag];exact oy,an,an,an⟩
    refine ⟨Y,X^n-Y,a,a,n,ey,ez.trans ?_,oy,oy.neg.close (by omega : a<n) ?_,?_,an,an,le_rfl⟩
    · rw [map_sub,(null_iff (X^n:k⟦X⟧)).mpr (dvd_refl _),zero_sub]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq)
    · rw [sub_neg_eq_add,sub_add_cancel]
    · refine ⟨C k ((2:k)⁻¹),?_,?_⟩
      · rw [isUnit_iff_constantCoeff]
        simp [NeZero.ne (2:k)]
      rw [half,show Y+(X^n-Y)=X^n by ring,mul_comm]
  obtain ⟨c,lt,oc⟩ := DJet.truncated d
  exact ⟨Y,Z,a,b,c,ey,ez,oy,oz,oc,an,bn,lt.le⟩

theorem detector (hn : 0<n) (jet : X^n ∣ F x y z)
    (seen : Seen (cut n x) (cut n y) (cut n z) (cut n (half y z)) r i s) :
    Answer n x y z (Accept (cut n x) (cut n y) (cut n z) (cut n (half y z)) r i s)
      (Last n r i s) := by
  obtain ⟨l,q,ox,ln,ex⟩ := Boundary.exists_ord n x
  obtain ⟨Y,Z,a,b,c,ey,ez,oy,oz,oh,an,bn,cn⟩ := replace_pair n y z
  have eh : cut n (half y z)=cut n (half Y Z) := by simp only [half,map_mul,map_add,ey,ez]
  have fe : cut n (F x y z)=cut n (F q Y Z) := by
    simp only [F,map_sub,map_pow,map_mul,ex,ey,ez,eh]
  rw [←null_iff,fe,null_iff] at jet
  rw [ex,ey,ez,eh] at seen ⊢
  exact transfer ex ey ez (bounded hn ox oy oz oh ln an bn cn jet seen)

end
end DFour.Dispatch

#print axioms DFour.Dispatch.zero_length
#print axioms DFour.Dispatch.reconstruct
#print axioms DFour.Dispatch.early
#print axioms DFour.Dispatch.image_floor
#print axioms DFour.Dispatch.len_iff
#print axioms DFour.Dispatch.Len.unique
#print axioms DFour.Dispatch.Len.flip
#print axioms DFour.Dispatch.measure
#print axioms DFour.Dispatch.selected
#print axioms DFour.Dispatch.read_all
#print axioms DFour.Dispatch.center_iff
#print axioms DFour.Dispatch.digit_iff
#print axioms DFour.Dispatch.residue_ok
#print axioms DFour.Dispatch.transfer
#print axioms DFour.Dispatch.exps_zero
#print axioms DFour.Dispatch.square_answer
#print axioms DFour.Dispatch.outside
#print axioms DFour.Dispatch.low_result
#print axioms DFour.Dispatch.bounded
#print axioms DFour.Dispatch.replace_pair
#print axioms DFour.Dispatch.detector
