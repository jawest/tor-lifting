import RSBump
import RSKernel
open PowerSeries Matrix TwoStep ManyStep SmithJet.Sym Finset
namespace RankSeq
noncomputable section
variable {k : Type} [Field k] {m n l p a b c N : ℕ}
theorem increase (L : Mat l m k⟦X⟧) (A : Mat m n k⟦X⟧) (R : Mat n p k⟦X⟧)
    (sl : Minors 0 (b+1) L) (sr : Minors 0 (c+1) R)
    (left : a+b ≤ m) (right : a+c ≤ n)
    (size : Minors 0 (a+1) A) (hl : L*A=0) (hr : A*R=0) :
    ∃ D, Near N D A ∧ ExactRank a D ∧ L*D=0 ∧ D*R=0 := by
  induction a with
  | zero =>
    refine ⟨A,(near_iff _ _).mpr rfl,⟨size,?_⟩,hl,hr⟩
    intro h
    have e := zero_dvd_iff.mp (h Fin.elim0 Fin.elim0)
    simp at e
  | succ a ih =>
    by_cases low : Minors 0 (a+1) A
    · obtain ⟨B,near,⟨sb,nb⟩,lb,br⟩ := ih (by omega) (by omega) low
      obtain ⟨I,J,_,_,non⟩ := witness B nb
      obtain ⟨x,x0,⟨i,xi⟩,lx⟩ := free_vec L sl I (by omega)
      obtain ⟨y,y0,⟨j,yj⟩,ry⟩ := free_vec Rᵀ sr.transpose J (by omega)
      let u (i : Fin m) := x i * X^N
      refine ⟨bump B u y,?_,⟨bump_small B u y sb,bump_large B u y sb I J non
        (by intro t; simp [u,x0]) y0 i j (mul_ne_zero xi (pow_ne_zero N X_ne_zero)) yj⟩,?_,?_⟩
      · intro s t
        change _ ∣ B s t + u s * y t - A s t
        rw [add_sub_right_comm]
        exact dvd_add (near s t) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      · apply Matrix.ext
        intro s t
        have z : (L*bump B u y) s t = (L*B) s t + (∑ j, L s j * x j) * X^N * y t := by
          simp only [Matrix.mul_apply,bump,u,of_apply,mul_add,sum_add_distrib,sum_mul,mul_assoc]
        rw [z,lx,lb];simp
      · apply Matrix.ext
        intro s t
        have z : (bump B u y*R) s t = (B*R) s t + u s * (∑ j, Rᵀ t j * y j) := by
          simp only [Matrix.mul_apply,bump,of_apply,add_mul,sum_add_distrib,transpose_apply,mul_sum,mul_assoc]
          congr 1
          exact sum_congr rfl fun j _ => by rw [mul_comm (y j)]
        rw [z,ry,br];simp
    exact ⟨A,(near_iff _ _).mpr rfl,⟨size,low⟩,hl,hr⟩
end
end RankSeq
