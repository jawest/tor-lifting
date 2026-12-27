import SYNormal
namespace SmithJet.Sym
open Matrix Finset PowerSeries
noncomputable section
variable {m n N r p : ℕ} {a : ℕ → ℕ} {k : Type} [Field k]
variable {A : Mat m n (ModT k N)} {M : Mat m n k⟦X⟧}

def TailZero {B : Type} [Zero B] (r : ℕ) (A : Mat m n B) : Prop :=
  ∀ (i : Fin m), r ≤ i.val → ∀ j,A i j=0

theorem TailZero.times {B : Type} [CommRing B] {A : Mat m n B} {l : ℕ}
    (h : TailZero r A) (C : Mat n l B) : TailZero r (A*C) := by
  intro i hi j
  simp [mul_apply,h i hi]

theorem TailZero.rank {B : Type} [CommRing B] {A : Mat m n B}
    (h : TailZero r A) : Minors 0 (r+1) A := by
  apply from_inj
  intro I J hi _
  obtain ⟨i,li⟩ : ∃ i, r ≤ (I i).val := by
    by_contra! hn
    have sub : univ.image (fun i => (I i).val) ⊆ range r := by
      intro l hl
      obtain ⟨i,_,rfl⟩ := mem_image.mp hl
      exact mem_range.mpr (hn i)
    have c := card_le_card sub
    rw [(indices (a:=fun _ => 0) I hi).1,card_range] at c
    omega
  rw [zero_dvd_iff]
  exact det_eq_zero_of_row_eq_zero i (fun j => h _ li _)

theorem Normal.tail (s : Normal a A) (h : Valid N r a) (ar : a r=N) :
    TailZero r (s.L.map (cut N)*A) := by
  have diag : TailZero r ((smith m n (X:k⟦X⟧) a).map (cut N)) := by
    intro i hi j
    have eq : a i.val=N := le_antisymm (h.cap _) (ar ▸ h.asc hi)
    simp only [smith,Matrix.map_apply,of_apply]
    split
    · rename_i e
      rw [←e,eq,null_iff]
    exact map_zero _
  have f := diag.times (s.V.map (cut N))
  rw [←s.eqn,Matrix.mul_assoc _ (s.R.map _) _,←Matrix.map_mul,s.rv,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_one] at f
  exact f

def rep (N : ℕ) (v : ModT k N) : k⟦X⟧ := by
  classical
  exact if v=0 then 0 else Classical.choose
    ((show Function.Surjective (cut (k:=k) N) from Ideal.Quotient.mk_surjective) v)

theorem rep_zero : rep N (0 : ModT k N)=0 := by simp [rep]

theorem rep_cut (A : Mat m n (ModT k N)) : (A.map (rep N)).map (cut N)=A := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,rep]
  split
  · rename_i e;rw [e,map_zero]
  exact Classical.choose_spec ((show Function.Surjective (cut (k:=k) N) from
    Ideal.Quotient.mk_surjective) (A i j))

theorem TailZero.represent (h : TailZero r A) : TailZero r (A.map (rep N)) :=
  fun i hi j => by rw [Matrix.map_apply,h i hi,rep_zero]

theorem Normal.ordinary (s : Normal a A) (h : Valid N r a) (ar : a r=N) :
    ∃ M : Mat m n k⟦X⟧, M.map (cut N)=A ∧ Minors 0 (r+1) M := by
  refine ⟨s.U * ((s.L.map (cut N)*A).map (rep N)),?_,((s.tail h ar).represent.rank).left _⟩
  rw [Matrix.map_mul,rep_cut,←Matrix.mul_assoc,←Matrix.map_mul,s.ul,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul]

variable {Y : Mat n n (ModT k N)}
theorem congr_sym {B : Type} [CommRing B] {A : Mat n n B}
    (sym : Aᵀ=A) (G : Mat n n B) : (G*A*Gᵀ)ᵀ=G*A*Gᵀ := by
  rw [transpose_mul,transpose_mul,transpose_transpose,sym,Matrix.mul_assoc]

theorem rep_sym (sym : Yᵀ=Y) : (Y.map (rep N))ᵀ=Y.map (rep N) :=
  congrArg (fun Z : Mat n n (ModT k N) => Z.map (rep N)) sym

theorem Normal.symmetric (s : Normal a Y) (h : Valid N r a) (ar : a r=N)
    (sym : Yᵀ=Y) :
    ∃ M : Mat n n k⟦X⟧, M.map (cut N)=Y ∧ Mᵀ=M ∧ Minors 0 (r+1) M := by
  let L := s.L.map (cut N)
  let C := L*Y*Lᵀ
  have zero : TailZero r C := (s.tail h ar).times _
  refine ⟨s.U*C.map (rep N)*s.Uᵀ,?_,congr_sym (rep_sym (congr_sym sym _)) _,
    (zero.represent.rank.left _).right _⟩
  have id : s.U.map (cut N)*L=1 := by unfold L;rw [←Matrix.map_mul,s.ul,Matrix.map_one _ (map_zero _) (map_one _)]
  have idt : Lᵀ*s.Uᵀ.map (cut N)=1 := by
    change Lᵀ*(s.U.map (cut N))ᵀ=1
    rw [←transpose_mul,id,transpose_one]
  rw [Matrix.map_mul,Matrix.map_mul,rep_cut]
  change s.U.map (cut N)*(L*Y*Lᵀ)*s.Uᵀ.map (cut N)=Y
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,id,Matrix.one_mul,Matrix.mul_assoc,idt,Matrix.mul_one]
end
end SmithJet.Sym
