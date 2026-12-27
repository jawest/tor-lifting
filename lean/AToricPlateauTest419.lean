import AToricPlateauActual419

namespace AToricPlateauTest419
open CategoryTheory AToricSymTests419 AToricJetSpecialize419 AToricHomologyTest419
open AToricPlateauActual419 AToricPlateauH1419
universe u
variable (k : Type u) [Field k]
def p : Bounds := ⟨1,1,1,1,by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem e_le_b : (3:ℕ)≤p.b := by decide
local notation "J" => AToricJetSpecialize419.D k (p.b+3)
local notation "τ" => t k (p.b+3)
local notation "G" => sourceTor k p 3 e_le_b 1 1
local notation "B" => sourceTor k p 3 e_le_b 1 (1+τ)

theorem endpoints_repair_the_false_positive :
    (∀ l : ℕ, kills (τ^l) (𝟙 G) ↔ 2≤l) ∧
    (∀ l : ℕ, kills (τ^l) (𝟙 B) ↔ 1≤l) := by
  have hgood : τ^(p.a+2*p.s)*((1:J)*1-1)=τ^6*(Units.val (1 : Jˣ)) := by
    have hz : τ^6=0 := t_nil k (p.b+3)
    rw [mul_one,sub_self,mul_zero,hz,zero_mul]
  have hbad : τ^(p.a+2*p.s)*((1:J)*(1+τ)-1)=τ^5*(Units.val (1 : Jˣ)) := by
    change τ^4*((1:J)*(1+τ)-1)=τ^5*1
    ring
  exact ⟨fun l => endpoint_threshold k p 3 e_le_b 1 1 6 1 (by decide) hgood l,
    fun l => endpoint_threshold k p 3 e_le_b 1 (1+τ) 5 1 (by decide) hbad l⟩

#print axioms endpoints_repair_the_false_positive
end AToricPlateauTest419
