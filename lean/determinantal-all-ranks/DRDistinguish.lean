import DRControl
import DRMain

namespace SmithJet.Test
noncomputable section
variable {B : Type} [CommRing B] {t : B}

def short_iso (t : B) :
    Blocks t 4 (len 3 2 P) ≃ₗ[B] Blocks t 4 (len 3 2 Q) :=
  LinearEquiv.piCongrRight fun i => by
    have e : ∀ j : Fin 4, len 3 2 P j.val=len 3 2 Q j.val := by decide
    change cyc t (len 3 2 P i.val) ≃ₗ[B] cyc t (len 3 2 Q i.val)
    rw [e i]

theorem wide_ne (c : ChainRing t 3) :
    ¬Nonempty (Blocks t 5 (len 3 2 P) ≃ₗ[B] Blocks t 5 (len 3 2 Q)) := by
  rintro ⟨e⟩
  have small : ∀ j : Fin 5, len 3 2 P j.val≤1 := by decide
  have left (v : Blocks t 5 (len 3 2 P)) : t^1 • v=0 := by
    funext i
    exact (ann c ((small i).trans (by decide : 1≤3)) 1).mpr (small i) (v i)
  have right (v : Blocks t 5 (len 3 2 Q)) : t^1 • v=0 := by
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [←map_smul,left,map_zero]
  have absurd : len 3 2 Q (4:Fin 5).val≤1 := by
    apply (ann c (by decide : len 3 2 Q (4:Fin 5).val≤3) 1).mp
    intro y
    have h := congrFun (right (Pi.single 4 y)) 4
    rwa [Pi.smul_apply,Pi.single_eq_same,Pi.zero_apply] at h
  exact (by decide : ¬len 3 2 Q (4:Fin 5).val≤1) absurd
end
end SmithJet.Test
