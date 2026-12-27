import EvenTor419

namespace EvenPresentation419
open Matrix hiding diag
open OddCentral419 EvenRead419 EvenCycles419 EvenTor419
universe u
variable {R : Type u} [CommRing R] {A B D E : M R}

def det2 (A : M R) := A 0 0*A 1 1-A 0 1*A 1 0
def adj2 (A : M R) : M R := !![A 1 1,-A 0 1;-A 1 0,A 0 0]

theorem reverse (h : A*B=1) : B*A=1 := by
  have d : det2 B*det2 A=1 := by
    have hd : det2 (A*B)=det2 B*det2 A := by
      simp only [det2,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    rw [←hd,h]
    simp [det2]
  let L : M R := det2 B • adj2 A
  have l : L*A=1 := by
    have eq : adj2 A*A=det2 A • (1 : M R) := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [adj2,det2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> ring
    rw [show L = _ from rfl,smul_mul_assoc,eq,smul_smul,d,one_smul]
  have g : L=B := by calc
    L = L*(A*B) := by rw [h,mul_one]
    _ = B := by rw [←mul_assoc,l,one_mul]
  exact g ▸ l

theorem content_mod (s : R) :
    Content A s ↔ (Ideal.Quotient.mk (Ideal.span {s})).mapMatrix A=0 := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h i j))
  intro h i j
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (congrArg (fun m : M (R ⧸ Ideal.span {s}) => m i j) h))

/-- A rank-two chain map with a section up to boundaries in degree zero.
No basis-change matrices are required to be invertible. -/
theorem content_back (L K H G : M R) (ha : L*A=D*K) (hs : L*G=1+D*H)
    (s : R) (h : Content D s) : Content A s := by
  let p : M R →+* M (R ⧸ Ideal.span {s}) := (Ideal.Quotient.mk _).mapMatrix
  have z : p D=0 := (content_mod s).mp h
  have sec : p G*p L=1 := reverse (by rw [←map_mul,hs,map_add,map_one,map_mul,z,zero_mul,add_zero])
  apply (content_mod s).mpr
  change p A = 0
  calc
    p A = p G*(p L*p A) := by rw [←mul_assoc,sec,one_mul]
    _ = 0 := by rw [←map_mul,ha,map_mul,z,zero_mul,mul_zero]

/-- Chain maps in both directions, with one composite homotopic to identity
at degrees zero and one. -/
structure Retract (A B D E : M R) where
  f₀ : M R
  f₁ : M R
  g₀ : M R
  g₁ : M R
  g₂ : M R
  s₀ : M R
  s₁ : M R
  s₂ : M R
  f_out : f₀*A=D*f₁
  g_out : g₀*D=A*g₁
  g_in : g₁*E=B*g₂
  gf_zero : g₀*f₀=1+A*s₀
  gf_one : g₁*f₁=1+B*s₂+s₁*A

theorem powers (r : Retract A B D E) (s : R) (h : Kills D E s) : Kills A B s := by
  intro v hv
  have c : D *ᵥ r.f₁ *ᵥ v = 0 := by
    rw [mulVec_mulVec,←r.f_out,←mulVec_mulVec,hv,mulVec_zero]
  obtain ⟨w,hw⟩ := h _ c
  have eq := congrArg (fun x => r.g₁ *ᵥ x) hw
  simp only [Matrix.mulVec_smul,mulVec_mulVec,r.g_in,r.gf_one,add_mulVec,one_mulVec] at eq
  rw [←mulVec_mulVec,←mulVec_mulVec,←mulVec_mulVec,hv,mulVec_zero,add_zero,smul_add] at eq
  refine ⟨r.g₂ *ᵥ w - s • (r.s₂ *ᵥ v),?_⟩
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,eq,add_sub_cancel_right]

theorem invariance {k : Type u} [Field k] {N : ℕ}
    {C U C' U' : M (OddJetOrders419.B k N)} {v e : ℕ}
    (r : Retract C U C' U') (p : Retract C' U' C U) :
    Data C U v e ↔ Data C' U' v e := by
  have a (s) : Content C s ↔ Content C' s :=
    ⟨content_back _ _ _ _ r.g_out r.gf_zero s,content_back _ _ _ _ p.g_out p.gf_zero s⟩
  have b (s) : Kills C U s ↔ Kills C' U' s := ⟨powers p s,powers r s⟩
  simp only [Data,a,b]

open OddJetOrders419 EvenMiddle419 EvenOrder419 EvenVisible419 EvenPrecision419

theorem replacement {k : Type u} [Field k] {N i a b q v e : ℕ}
    {x y z : OddJetOrders419.B k N} (jet : x*y=z^(2*i))
    (hi : 0 < i) (hx : Visible x a) (hy : Visible y b) (hz : Visible z q)
    (bal : a+b=2*i*q) {D E : M (OddJetOrders419.B k N)}
    (r : Retract (square x y (z^i)) (squareAdj x y (z^i)) D E)
    (p : Retract D E (square x y (z^i)) (squareAdj x y (z^i)))
    (data : Data D E v e) :
    Reading jet v e ∧ v=min a b ∧ Profile x y z i v e := by
  have g := (invariance r p).mpr data
  obtain ⟨l,d,h⟩ := detect jet hi hx hy hz bal
  have m := (reading_iff jet).mpr g
  obtain ⟨rfl,rfl⟩ := read_unique g ((reading_iff jet).mp d)
  exact ⟨m,rfl,h⟩

open EvenCut419 EvenSample419
variable (K : Type u) [Field K]
local notation "π" => cut K 7

/-- All powers have the same vanishing answers, but the two contents differ.
This makes no assertion about an isomorphism of the underlying Tor groups. -/
theorem need_content :
    let x := π (EvenSample419.A K 3)
    let y := π (Bbad K 5)
    let x' := π (EvenSample419.A K 2)
    let y' := π (Bgood K 6)
    let z := π (Z K)
    ∃ (j : x*y=z^(2*2)) (j' : x'*y'=z^(2*2)),
      Reading j 3 2 ∧ Reading j' 2 2 ∧
      (∀ n, Vanishes x y z j n ↔ Vanishes x' y' z j' n) ∧
      ¬ Formal x y z 2 ∧ Formal x' y' z 2 := by
  obtain ⟨j,_,_,_,_,_,hbad,_⟩ := EvenTor419.check K 3 5 (by decide) (by decide) rfl
  have hg := (residual K (a:=2) (b:=6) rfl).1
  have j' : π (EvenSample419.A K 2)*π (Bgood K 6)=π (Z K)^(2*2) := by
    rw [←map_pow,←map_mul,hg]
  have hz : Visible (π (Z K)) 2 := order K (by decide) (by simp [unitSeries])
  have hx : Visible (π (EvenSample419.A K 3)) 3 := order K (by decide) (by simp [unitSeries])
  have hy : Visible (π (Bbad K 5)) 5 := order K (by decide) (by simp [unitSeries])
  have hx' : Visible (π (EvenSample419.A K 2)) 2 := order K (by decide) (by simp [unitSeries])
  have hy' : Visible (π (Bgood K 6)) 6 := order K (by decide) (by simp [unitSeries])
  have ok : Formal (π (EvenSample419.A K 2)) (π (Bgood K 6)) (π (Z K)) 2 :=
    ⟨EvenSample419.A K 2,Bgood K 6,Z K,rfl,rfl,rfl,hg⟩
  obtain ⟨n,d,p⟩ := detect j (by decide) hx hy hz rfl
  obtain ⟨n',d',p'⟩ := detect j' (by decide) hx' hy' hz rfl
  have e : n=2 := profile_unique p (strict K 3 5 (by decide) (by decide) rfl).1
  have e' : n'=2 := p'.2.2.1.mp ok
  subst n n'
  exact ⟨j,j',d,d',fun l => (d.2 l).trans (d'.2 l).symm,hbad,ok⟩

#print axioms replacement
#print axioms need_content
#print axioms invariance
end EvenPresentation419
