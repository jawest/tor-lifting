import RSGlue
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym
namespace QuiverJet
noncomputable section
variable {V E : Type} {k : Type} [Field k] {N M : ℕ}

structure Shape (V E : Type) where
  src : E → V
  dst : E → V
  dim : V → ℕ

variable (q : Shape V E)
abbrev AtV (v : V) := Fin (q.dim v)
abbrev Rep (k : Type) [Field k] :=
  ∀ e, Matrix (AtV q (q.dst e)) (AtV q (q.src e)) k⟦X⟧
abbrev Out (v : V) := Σ (e : {e // q.src e = v}), AtV q (q.dst e.val)
abbrev Inp (v : V) := Σ (f : {f // q.dst f = v}), AtV q (q.src f.val)

def row {v : V} {e : E} (h : q.src e = v) (j : AtV q (q.dst e)) : Out q v :=
  ⟨⟨e,h⟩,j⟩
def col {v : V} {f : E} (h : q.dst f = v) (j : AtV q (q.src f)) : Inp q v :=
  ⟨⟨f,h⟩,j⟩

def outgoing (D : Rep q k) (v : V) : Matrix (Out q v) (AtV q v) k⟦X⟧ :=
  Matrix.of fun t j => D t.1.val t.2 (Fin.cast (congrArg q.dim t.1.property.symm) j)
def incoming (D : Rep q k) (v : V) : Matrix (AtV q v) (Inp q v) k⟦X⟧ :=
  Matrix.of fun i t => D t.1.val (Fin.cast (congrArg q.dim t.1.property.symm) i) t.2

/-- Every length-two path vanishes modulo (x). Distinct parallel arrows
and the two occurrences of a loop remain labeled. -/
def Paths (D : Rep q k) (x : k⟦X⟧) :=
  ∀ v i j, x ∣ (outgoing q D v * incoming q D v) i j

def Local (N : ℕ) (D : Rep q k) (x : k⟦X⟧) :=
  ∀ v, ∃ L R, Near N L (outgoing q D v) ∧ Near N R (incoming q D v) ∧
    ∀ i j, x ∣ (L*R) i j

def OutChoice (L : ∀ v, Matrix (Out q v) (AtV q v) k⟦X⟧) : Rep q k :=
  fun e => (L (q.src e)).submatrix (row q (e:=e) rfl) id
def InChoice (R : ∀ v, Matrix (AtV q v) (Inp q v) k⟦X⟧) : Rep q k :=
  fun f => (R (q.dst f)).submatrix id (col q (f:=f) rfl)

theorem rows {v : V} {e : E} (h : q.src e = v)
    (L : ∀ v, Matrix (Out q v) (AtV q v) k⟦X⟧)
    (P : ∀ a, Matrix (AtV q (q.dst a)) (AtV q (q.dst a)) k⟦X⟧)
    (D : Rep q k) (eqn : D e = P e * OutChoice q L e) :
    (outgoing q D v).submatrix (row q h) id =
      P e * (L v).submatrix (row q h) id := by
  subst v
  exact eqn

theorem cols {v : V} {f : E} (h : q.dst f = v)
    (R : ∀ v, Matrix (AtV q v) (Inp q v) k⟦X⟧)
    (Q : ∀ a, Matrix (AtV q (q.src a)) (AtV q (q.src a)) k⟦X⟧)
    (D : Rep q k) (eqn : D f = InChoice q R f * Q f) :
    (incoming q D v).submatrix id (col q h) =
      (R v).submatrix id (col q h) * Q f := by
  subst v
  exact eqn

theorem preserve
    (L : ∀ v, Matrix (Out q v) (AtV q v) k⟦X⟧)
    (R : ∀ v, Matrix (AtV q v) (Inp q v) k⟦X⟧)
    (P : ∀ a, Matrix (AtV q (q.dst a)) (AtV q (q.dst a)) k⟦X⟧)
    (Q : ∀ a, Matrix (AtV q (q.src a)) (AtV q (q.src a)) k⟦X⟧)
    (D : Rep q k) (left : ∀ e, D e = P e * OutChoice q L e)
    (right : ∀ e, D e = InChoice q R e * Q e)
    {x : k⟦X⟧} (p : ∀ v i j, x ∣ (L v * R v) i j) : Paths q D x := by
  rintro v ⟨⟨e,he⟩,i⟩ ⟨⟨f,hf⟩,j⟩
  change x ∣ ((outgoing q D v).submatrix (row q he) id *
    (incoming q D v).submatrix id (col q hf)) i j
  rw [rows q he L P D (left e),cols q hf R Q D (right f),
      ← Matrix.mul_assoc, Matrix.mul_assoc (P e)]
  exact RankSeq.product_stable
    (B:= (L v).submatrix (row q he) id * (R v).submatrix id (col q hf))
    (fun a b => p v (row q he a) (col q hf b)) (P e) (Q f) i j

theorem local_to_global (A : Rep q k) {x : k⟦X⟧} (h : Local q N A x) :
    ∃ D : Rep q k, (∀ e, Near N (D e) (A e)) ∧ Paths q D x := by
  choose L R l r p using h
  have nl (e : E) : Near N (OutChoice q L e) (A e) :=
    fun i j => l (q.src e) (row q (e:=e) rfl i) j
  have nr (e : E) : Near N (InChoice q R e) (A e) :=
    fun i j => r (q.dst e) i (col q (f:=e) rfl j)
  choose P Q u z using fun e => splice (InChoice q R e) (OutChoice q L e)
    (((near_iff _ _).mp (nl e)).trans ((near_iff _ _).mp (nr e)).symm)
  exact ⟨fun e => P e * OutChoice q L e,
    fun e => (near_iff _ _).mpr ((z e).trans ((near_iff _ _).mp (nl e))),
    preserve q L R P Q _ (fun _ => rfl) u p⟩

theorem global_to_local {A D : Rep q k} {x : k⟦X⟧} (near : ∀ e, Near N (D e) (A e))
    (p : Paths q D x) : Local q N A x :=
  fun v => ⟨outgoing q D v,incoming q D v,fun i _ => near i.1.val i.2 _,
    fun _ j => near j.1.val _ j.2,p v⟩
end
end QuiverJet
