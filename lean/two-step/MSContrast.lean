import MSHom
open Matrix PowerSeries SmithJet TwoStep
namespace ManyStep
noncomputable section
variable {R : Type} [CommRing R]

/-- Four relevant rank-one terms, padded with unused zero differentials. -/
def single (t : R) : Seq (fun _ => Fin 1) R
  | 0 => t • (1 : Matrix (Fin 1) (Fin 1) R)
  | _+1 => 0

def middle (t : R) : Pairs (fun _ => Fin 1) R
  | 0 => 0
  | 1 => t • (1 : Matrix (Fin 1) (Fin 1) R)
  | _+2 => 0

theorem unsaturated (t : R) (nz : t ≠ 0) (sq : t*t = 0) :
    (∀ i, single t i * single t (i+1) = 0) ∧
    middle t ∈ cocycles (single t) ∧ AmbientDepth t (single t) (middle t) 1 ∧
    ¬ InDepth t (single t) (middle t) 1 := by
  refine ⟨fun _ => Matrix.mul_zero _,?_,?_,?_⟩
  · intro i
    change single t i * middle t (i+1) = middle t i * single t (i+2)
    cases i with
    | zero =>
      simp only [single,middle,Matrix.smul_mul,Matrix.one_mul,
        ←MulAction.mul_smul,sq,zero_smul,Matrix.mul_zero]
    | succ i => simp [single]
  · refine ⟨project (single t) (middle (1:R)),?_⟩
    rw [pow_one,←map_smul]
    congr 1
    funext i
    match i with
    | 0 => simp [middle]
    | 1 => simp [middle]
    | j+2 => simp [middle]
  · intro h
    obtain ⟨U,W,hW,e⟩ := (depth_test _ _ _ _).mp h
    have hz := hW 0
    change single t 0 * W 1 = W 0 * single t 2 at hz
    simp only [single,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_zero] at hz
    have hw := congrFun e 1
    change middle t 1 = single t 1 * U 2 + U 1 * single t 2 + t^1 • W 1 at hw
    simp only [middle,single,Matrix.zero_mul,Matrix.mul_zero,pow_one,hz,add_zero] at hw
    exact nz (by simpa using congrArg (fun M => M 0 0) hw)

theorem contrast (k : Type) [Field k] :
    let t := cut 2 (X:k⟦X⟧)
    middle t ∈ cocycles (single t) ∧ AmbientDepth t (single t) (middle t) 1 ∧
      ¬ InDepth t (single t) (middle t) 1 := by
  intro t
  have nz : t ≠ 0 := by
    intro h
    have bad := (null_iff _).mp h
    have low := (sharp (k:=k) (n:=2) (a:=1) (u:=1) (by simp)).mp (by simpa using bad)
    omega
  have sq : t*t = 0 := by
    unfold t; rw [←map_mul,←pow_two]
    exact (null_iff _).mpr (dvd_refl _)
  exact (unsaturated t nz sq).2
end
end ManyStep
