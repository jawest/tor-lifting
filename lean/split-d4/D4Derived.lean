import AToricFixed419
import AToricHomologyTest419
import D4All

noncomputable section
namespace DFour.Derived
open CategoryTheory CategoryTheory.Limits
open AToricScalar419 AToricPeriodicExact419 AToricFixed419 AToricAdjacentChain419
open AToricHomologyTest419
set_option maxHeartbeats 160000

variable {R B : Type} [CommRing R] [CommRing B]

/-- J=diag(1,-1) in degree 1 and swap in degrees 0,2
intertwine the signed Type A resolution and the split D4 matrices. -/
theorem signs (x a b t : B) :
    (∀ v : F B, matrix (-a) (-x) x b v=0 →
      ∃ w : F B, matrix b x (-x) (-a) w = t • (𝟙 (F B)) v) ↔ Orders.Short x a b t := by
  rw [Orders.short_iff]
  constructor
  · intro h v hv
    have h₁ : matrix (-a) (-x) x b (v.1,-v.2)=0 := by
      change (-a*v.1 + -x * -v.2,x*v.1 + b * -v.2)=(0,0)
      change (x*v.1 + -b*v.2,-a*v.1 + x*v.2)=(0,0) at hv
      apply Prod.ext
      · simpa using congrArg Prod.snd hv
      · simpa using congrArg Prod.fst hv
    obtain ⟨w,hw⟩ := h _ h₁
    refine ⟨(w.2,w.1),?_⟩
    change (b*w.1 + x*w.2,-x*w.1 + -a*w.2)=(t*v.1,t * -v.2) at hw
    change (x*w.2 + b*w.1,a*w.2 + x*w.1)=(t*v.1,t*v.2)
    apply Prod.ext
    · simpa [add_comm] using congrArg Prod.fst hw
    · have hw' : -x*w.1 + -a*w.2=t * -v.2 := congrArg Prod.snd hw
      change a*w.2+x*w.1=t*v.2
      linear_combination -hw'
  intro h v hv
  have h₁ : d x a b (v.1,-v.2)=0 := by
    change (-a*v.1 + -x*v.2,x*v.1 + b*v.2)=(0,0) at hv
    change (x*v.1 + -b * -v.2,-a*v.1 + x * -v.2)=(0,0)
    apply Prod.ext
    · simpa using congrArg Prod.snd hv
    · simpa using congrArg Prod.fst hv
  obtain ⟨w,hw⟩ := h _ h₁
  refine ⟨(w.2,w.1),?_⟩
  change (x*w.1 + b*w.2,a*w.1 + x*w.2)=(t*v.1,t * -v.2) at hw
  change (b*w.2 + x*w.1,-x*w.2 + -a*w.1)=(t*v.1,t*v.2)
  apply Prod.ext
  · simpa [add_comm] using congrArg Prod.fst hw
  · have hw' : a*w.1+x*w.2=t * -v.2 := congrArg Prod.snd hw
    change -x*w.2 + -a*w.1=t*v.2
    linear_combination -hw'

abbrev scalar {C : Type} [CommRing C] (f : C →+* B) : ModuleCat.{0} C ⥤ ModuleCat.{0} B :=
  ModuleCat.extendScalars.{0,0,0} f

abbrev applied {C : Type} [CommRing C] (f : C →+* B)
    {M : ModuleCat.{0} C} (P : ProjectiveResolution M) :=
  ((scalar f).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex

variable [IsDomain R] (g x a b : R)
local notation "π₀" => fixedMk g
variable (f : Q g →+* B)
abbrev tor : ModuleCat.{0} B := ((ModuleCat.extendScalars.{0,0,0} f).leftDerived 1).obj (ModuleCat.of (Q g) (FI g x a))

variable (he : g=rel x x a b) (hg : g≠0) (hx : Prime x) (ha : ¬ x ∣ a)
local notation "P₀" => fixedResolution g x x a b he hg hx ha
local notation "E" => ciso f
local notation "S₀" => scalar f
local notation "K₀" => applied f P₀

def slice (B : Type) [CommRing B] :=
  HomologicalComplex.shortComplexFunctor' (ModuleCat B) (ComplexShape.down ℕ) 2 1 0

def via (B : Type) [CommRing B] :
    (HomologicalComplex.homologyFunctor (ModuleCat B) (ComplexShape.down ℕ) 1) ≅
      slice B ⋙ ShortComplex.homologyFunctor (ModuleCat B) :=
  HomologicalComplex.homologyFunctorIso' _ _ 2 1 0
    (by apply ComplexShape.prev_eq'; rfl) (by simp)

include he hg hx ha in
theorem actual (t : B) : kills t (𝟙 (tor g x a f)) ↔
    Orders.Short (f (π₀ x)) (f (π₀ a)) (f (π₀ b)) t := by
  let S := (slice B).obj K₀
  let i : tor g x a f ≅ S.homology :=
    (P₀).isoLeftDerivedObj (S₀) 1 ≪≫ (via B).app (K₀)
  have w : (𝟙 S : S ⟶ S).τ₂ ≫ (E).hom = (E).hom ≫ 𝟙 (F B) := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp,Category.comp_id]
  have eq (j : ℕ) : (P₀).complex.d (j+1) j = dif (π₀ x) (π₀ x) (π₀ a) (π₀ b) j :=
    ChainComplex.of_d (fun _ => F (Q g))
      (dif (π₀ x) (π₀ x) (π₀ a) (π₀ b)) (dif_square _ _ _ _ (fact g x x a b he)) j
  refine (kills_congr i i t _ (ShortComplex.homologyMap (𝟙 S)) (by simp)).trans ?_
  refine (kills_coordinates (𝟙 S) t E E E E
    (matrix (-f (π₀ a)) (-f (π₀ x)) (f (π₀ x)) (f (π₀ b)))
    (matrix (f (π₀ b)) (f (π₀ x)) (-f (π₀ x)) (-f (π₀ a))) (𝟙 (F B)) ?_ ?_ w).trans
      (signs _ _ _ _)
  · change (S₀).map ((P₀).complex.d (0+1) 0) ≫ (E).hom = _
    rw [eq 0,dif,if_pos (by decide),extend_signedOdd]
  · change (S₀).map ((P₀).complex.d (1+1) 1) ≫ (E).hom = _
    rw [eq 1,dif,if_neg (by decide),extend_signedEven]
end DFour.Derived
end

noncomputable section
namespace DFour.Derived
open CategoryTheory AToricHomologyTest419 AToricPeriodicExact419 AToricFixed419
open Orders PowerSeries
set_option maxHeartbeats 420000
variable {k : Type} [Field k] {n i j l : ℕ} {u v w : k⟦X⟧}

abbrev surf (k : Type) [Field k] :=
  (Polynomial.X : Polynomial (Plane k))^2-Polynomial.C (Y k * Z k * L k)

def ep (f : Q (surf k) →+* ModT k n) (a : Plane k) (h : ℕ) :=
  ∀ m, kills (cut n ((X:k⟦X⟧)^m)) (𝟙 (tor (surf k) Polynomial.X (Polynomial.C a) f)) ↔ h≤m

theorem read (f : Q (surf k) →+* ModT k n) (a b : Plane k)
    (eq : Y k * Z k * L k = a*b) (ha : a≠0) (hb : b≠0)
    (hx : f (fixedMk (surf k) Polynomial.X)=0)
    (fa : f (fixedMk (surf k) (Polynomial.C a))=cut n u)
    (fb : f (fixedMk (surf k) (Polynomial.C b))=cut n (v*w))
    (ou : DJet.Val u i) (ov : DJet.Val v j) (ow : DJet.Val w l)
    (hn : i≤n) :
    ep f a (min i (i+j+l-n)) := by
  have eg : surf k = rel Polynomial.X Polynomial.X (Polynomial.C a) (Polynomial.C b) := by
    rw [surf,eq,map_mul,sq,rel]
  have hg : surf k≠0 := by
    intro bad
    have e := congrArg Polynomial.constantCoeff bad
    have ze : Polynomial.constantCoeff (Polynomial.X : Polynomial (Plane k))=0 := Polynomial.coeff_X_zero
    rw [eg,rel,map_sub,map_mul,map_mul,ze,zero_mul,zero_sub,map_zero,neg_eq_zero] at e
    have ea : Polynomial.constantCoeff (Polynomial.C a)=a := by simp
    have eb : Polynomial.constantCoeff (Polynomial.C b)=b := by simp
    rw [ea,eb] at e
    exact mul_ne_zero ha hb e
  have nd : ¬ Polynomial.X ∣ Polynomial.C a := by
    intro h
    exact ha (by simpa using Polynomial.X_dvd_iff.mp h)
  intro m
  rw [actual (surf k) Polynomial.X (Polynomial.C a) (Polynomial.C b) f
    eg hg Polynomial.prime_X nd,hx,fa,fb]
  simpa only [map_zero] using
    Dispatch.zero_length (x:=(0:k⟦X⟧)) (dvd_zero (X^n)) ou ov ow hn m

def evalPlane (u v : k⟦X⟧) : Plane k →+* k⟦X⟧ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (C k) u) v

theorem liftZero {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (g : A)
    (hg : ρ g=0) :
    let q : Polynomial A := Polynomial.X ^ 2 - Polynomial.C g
    ∃ f : Q q →+* B, f (fixedMk q Polynomial.X)=0 ∧
      ∀ a, f (fixedMk q (Polynomial.C a))=ρ a := by
  intro q
  let ψ := Polynomial.eval₂RingHom ρ (0:B)
  have kernel : ψ q=0 := by
    change ψ (Polynomial.X ^ 2 - Polynomial.C g)=0
    simp [ψ,hg]
  let I : Ideal (Polynomial A) := Ideal.span {q}
  have kill : ∀ a, a∈I → ψ a=0 := by
    intro a ha
    obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,kernel,zero_mul]
  refine ⟨Ideal.Quotient.lift I ψ kill,?_,?_⟩
  · simp [I,fixedMk,ψ]
  intro a
  simp [I,fixedMk,ψ]

theorem sample [NeZero (2:k)] (ou : DJet.Val u i) (ov : DJet.Val v j)
    (oh : DJet.Val (half u v) l) (ni : i<n) (nj : j<n) (nl : l<n)
    (low : n ≤ i+j+l) (hi : i+j+l<2*n) :
    ∃ f : Q (surf k) →+* ModT k n,
      f (fixedMk (surf k) Polynomial.X)=0 ∧
      f (fixedMk (surf k) (Polynomial.C (Y k)))=cut n u ∧
      f (fixedMk (surf k) (Polynomial.C (Z k)))=cut n v ∧
      ∃ A B C, ep f (Y k) A ∧ ep f (Z k) B ∧ ep f (L k) C ∧
        ¬Lifts n 0 u v ∧
        ∀ m, Reaches n m 0 u v ↔ m≤max (A+B+C) (n+max A (max B C)) := by
  let h := half u v
  have ey : evalPlane u v (Y k)=u := by simp [evalPlane,Y]
  have ez : evalPlane u v (Z k)=v := by simp [evalPlane,Z]
  have eh : evalPlane u v (L k)=h := by simp [evalPlane,L,Y,Z,h,half]
  let ρ := (cut n).comp (evalPlane u v)
  have kernel : ρ (Y k * Z k * L k)=0 := by
    change cut n (evalPlane u v (Y k * Z k * L k)) = 0
    rw [null_iff,map_mul,map_mul,ey,ez,eh,((ou.mul ov).mul oh).dvd]
    exact low
  obtain ⟨f,hx,fa⟩ : ∃ f : Q (surf k) →+* ModT k n,
      f (fixedMk (surf k) Polynomial.X)=0 ∧
      ∀ a, f (fixedMk (surf k) (Polynomial.C a))=cut n (evalPlane u v a) :=
    liftZero ρ _ kernel
  have ny : Y k≠0 := by
    intro h'
    rw [h',map_zero] at ey
    exact Nat.not_succ_le_self i (ou.dvd.mp (by rw [←ey];exact dvd_zero (X^(i+1))))
  have nz : Z k≠0 := by simp [Z]
  have nh : L k≠0 := by
    intro h'
    rw [h',map_zero] at eh
    exact Nat.not_succ_le_self l (oh.dvd.mp (by change X^(l+1) ∣ h;rw [←eh];exact dvd_zero _))
  have ey' := fa (Y k)
  have ez' := fa (Z k)
  have eh' := fa (L k)
  rw [ey] at ey'
  rw [ez] at ez'
  rw [eh] at eh'
  have ev := Dispatch.early (x:=(0:k⟦X⟧)) (dvd_zero (X^n)) ou ov oh ni nj nl (by omega)
  refine ⟨f,hx,ey',ez',min i (i+j+l-n),min j (i+j+l-n),min l (i+j+l-n),?_,?_,?_,
    ev.1,?_⟩
  · exact read f _ (Z k * L k) (mul_assoc _ _ _) ny (mul_ne_zero nz nh) hx ey'
      (by rw [fa,map_mul,ez,eh]) ou ov oh ni.le
  · rw [show i+j+l=j+i+l by omega]
    exact read f _ (Y k * L k) (by ring) nz (mul_ne_zero ny nh) hx ez'
      (by rw [fa,map_mul,ey,eh]) ov ou oh nj.le
  · rw [show i+j+l=l+i+j by omega]
    exact read f _ (Y k * Z k) (mul_comm _ _) nh (mul_ne_zero ny nz) hx eh'
      (by rw [fa,map_mul,ey,ez]) oh ou ov nl.le
  intro m
  rw [ev.2]
  exact iff_of_eq (congrArg (m≤·) (Dispatch.reconstruct low).symm)

end DFour.Derived
end
#print axioms DFour.Derived.signs
#print axioms DFour.Derived.actual
#print axioms DFour.Derived.read
#print axioms DFour.Derived.liftZero
#print axioms DFour.Derived.sample

