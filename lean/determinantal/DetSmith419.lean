import DetNative419
noncomputable section
namespace Det419
open CategoryTheory CategoryTheory.Limits
open Matrix
open scoped Matrix ChangeOfRings TensorProduct
set_option maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R B : Type} [CommRing R] [CommRing B]

def basisIso (U : (Matrix ι ι B)ˣ) : Space ι B ≅ Space ι B where
  hom := action U.val
  inv := action U.inv
  hom_inv_id := by
    apply ModuleCat.hom_ext;apply LinearMap.ext;intro v
    change U.inv *ᵥ U.val *ᵥ v=v
    rw [mulVec_mulVec,U.inv_val,one_mulVec]
  inv_hom_id := by
    apply ModuleCat.hom_ext;apply LinearMap.ext;intro v
    change U.val *ᵥ U.inv *ᵥ v=v
    rw [mulVec_mulVec,U.val_inv,one_mulVec]

def adjUnit (U : (Matrix ι ι B)ˣ) : (Matrix ι ι B)ˣ where
  val := U.val.adjugate
  inv := U.inv.adjugate
  val_inv := by rw [←adjugate_mul_distrib,U.inv_val,adjugate_one]
  inv_val := by rw [←adjugate_mul_distrib,U.val_inv,adjugate_one]

def smithIso (X Y : Matrix ι ι B) (h : X.det=0) (d : Y.det=0)
    (P Q : (Matrix ι ι B)ˣ) (e : X=P.val*Y*Q.val) :
    pair X h ≅ pair Y d := by
  refine ShortComplex.isoMk (basisIso (Q*adjUnit Q*adjUnit P)) (basisIso Q) (basisIso P⁻¹) ?_ ?_
  · apply ModuleCat.hom_ext;apply LinearMap.ext;intro v
    change Y.adjugate *ᵥ ((Q.val*Q.val.adjugate*P.val.adjugate) *ᵥ v) =
      Q.val *ᵥ X.adjugate *ᵥ v
    rw [mulVec_mulVec,mulVec_mulVec,e,adjugate_mul_distrib,adjugate_mul_distrib,
      ←Matrix.mul_assoc Q.val, Q.val.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul]
  · apply ModuleCat.hom_ext;apply LinearMap.ext;intro v
    change Y *ᵥ Q.val *ᵥ v = P.inv *ᵥ X *ᵥ v
    rw [mulVec_mulVec,mulVec_mulVec,e,←Matrix.mul_assoc,←Matrix.mul_assoc,P.inv_val,Matrix.one_mul]

variable (k : Type) [Field k]
abbrev generic (ι : Type) := mvPolynomialX ι ι k
theorem generic_regular (ι : Type) [Fintype ι] [DecidableEq ι] : (generic k ι).det≠0 := by
  intro e
  let f : MvPolynomial (ι × ι) k →ₐ[k] k := MvPolynomial.aeval (fun p : ι × ι => (1 : Matrix ι ι k) p.1 p.2)
  have g : f.mapMatrix (generic k ι)=1 := mvPolynomialX_mapMatrix_aeval k _
  have z := congrArg f e
  rw [AlgHom.map_det,g,det_one,map_zero] at z
  exact one_ne_zero z

variable [Algebra k B]
def point (Y : Matrix ι ι B) (h : Y.det=0) : hypersurface (generic k ι).det →+* B :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval (fun p : ι × ι => Y p.1 p.2)).toRingHom (by
    intro a ha
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    change MvPolynomial.aeval (fun p : ι × ι => Y p.1 p.2) (generic k ι).det * _ = _
    rw [AlgHom.map_det,mvPolynomialX_mapMatrix_aeval k Y,h,zero_mul])

theorem specialize (Y : Matrix ι ι B) (h : Y.det=0) :
    ((generic k ι).map (red (generic k ι).det)).map (point k Y h)=Y :=
  mvPolynomialX_mapMatrix_aeval k Y
end Det419
