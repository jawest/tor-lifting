import SeriesActual419
import SeriesAll419
import SeriesLift419
import SeriesStrict419

noncomputable section
namespace OddSeries419
open CategoryTheory AToricHomologyTest419
open AToricJetSpecialize419 (D t coeff coeff_neg coeff_tpow)
variable (k : Type) [Field k]

theorem strict_exponents (i n : ℕ) :
    (kills (t k (3*i+7)^n) (torArrow (goodPlateau k (strict_family i))) ↔ 3*i+2 ≤ n) ∧
    (kills (t k (3*i+7)^n) (torArrow (badPlateau k (strict_family i))) ↔ 3*i+3 ≤ n) := by
  obtain ⟨g,w⟩ := (actual (k:=k) (strict_family i) n).2.2
  rw [g,w]
  omega

local notation "T" => t k 7

theorem signed_entry : T^3 - T*(T^2+T^3) = -T^4 ∧ -T^4 ≠ 0 := by
  refine ⟨by ring,neg_ne_zero.mpr ?_⟩
  exact fun hh => absurd ((zero_pow k 7 4).mp hh) (by decide)

theorem opposite_fails (h : (-1:k) ≠ 1) : T^3 - T*(T^2+T^3) ≠ T^4 := by
  rw [(signed_entry k).1]
  intro he
  have e := congrArg (fun z => coeff k 7 z ⟨4,by decide⟩) he
  exact h (by simpa only [coeff_neg,coeff_tpow,if_pos rfl] using e)

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
theorem signed_F₃ : t (ZMod 3) 7 ^ 3 - t (ZMod 3) 7 * (t (ZMod 3) 7 ^ 2 +
    t (ZMod 3) 7 ^ 3) ≠ t (ZMod 3) 7 ^ 4 := opposite_fails (ZMod 3) (by decide)

end OddSeries419
