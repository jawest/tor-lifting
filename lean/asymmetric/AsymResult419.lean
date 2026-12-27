import AsymJet419
noncomputable section
namespace Asym419
open CategoryTheory CategoryTheory.Limits AToricScalar419 AToricAdjacentChain419
open AToricJetSpecialize419 AToricPlateauRing419
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

open AToricHomologyTest419
variable (k : Type) [Field k] (N : ℕ)
local notation "J" => AToricJetSpecialize419.D k N
local notation "τ" => AToricJetSpecialize419.t k N

variable (i j g : ℕ)
variable {x y z : AToricJetSpecialize419.D k N}
  (p : x*y=z^i*(z^g*z^j))
local notation "S" => source k N i j g p
local notation "T" => target k N i j g p
local notation "F₀" => incl k N i j g p

theorem actual_profile {a b r u d : ℕ} {X Y : J}
    (hx : x=z^j*X) (hy : y=z^i*Y)
    (oa : ordEq (z^i) (τ^a)) (ob : ordEq (z^j) (τ^b)) (od : ordEq (z^g-X*Y) (τ^d))
    (nu : u ≤ N) (au : a ≤ u) (bu : b ≤ u) (hr : r+u=a+b)
    (dx : τ^(u-b) ∣ X) (dy : τ^(u-a) ∣ Y) (h : ℕ) (eh : h=a+b+d) :
    (∀ l, kills (τ^l) (𝟙 S) ↔ b≤l ∨ h≤N+l) ∧
    (∀ l, kills (τ^l) (𝟙 T) ↔ a≤l ∨ h≤N+l) ∧
    (N+b ≤ h → ∀ n, kills (τ^(r+n)) F₀ ↔ N+u≤h+n ∨ u≤a+n) := by
  obtain ⟨es,et,eq⟩ := profile k N hx hy oa ob od nu au bu hr dx dy h eh
  exact ⟨fun l => (source_iff k N i j g p l).trans (es l),
    fun l => (target_iff k N i j g p l).trans (et l),
    fun e n => (image_iff k N i j g p _).trans (eq e n)⟩

/-- Exact consequence of the three threshold predicates. -/
theorem precision {a b r u h : ℕ} (ap : 0<a) (bp : 0<b)
    (au : a≤u) (bu : b≤u) (hr : r+u=a+b) (hn : N≤h)
    (profile' : (∀ l, kills (τ^l) (𝟙 S) ↔ b≤l ∨ h≤N+l) ∧
      (∀ l, kills (τ^l) (𝟙 T) ↔ a≤l ∨ h≤N+l) ∧
      (N+b ≤ h → ∀ n, kills (τ^(r+n)) F₀ ↔ N+u≤h+n ∨ u≤a+n)) :
    ((¬kills (τ^(b-1)) (𝟙 S)) ∧ kills (τ^r) F₀ ↔ N+u≤h ∨ (a=u ∧ N+b≤h)) ∧
    ((¬kills (τ^(b-1)) (𝟙 S)) ∧ (¬kills (τ^(a-1)) (𝟙 T)) ∧ kills (τ^r) F₀ ↔ N+u≤h) ∧
    (∀ Ls Lt : ℕ, (∀ l, kills (τ^l) (𝟙 S) ↔ Ls≤l) →
      (∀ l, kills (τ^l) (𝟙 T) ↔ Lt≤l) →
      Ls=min b (h-N) ∧ Lt=min a (h-N) ∧
      (h<N+max a b → h=N+max Ls Lt)) ∧
    (N+max a b≤h → h<N+u → ∀ Q : ℕ, (∀ l, kills (τ^l) F₀ ↔ Q≤l) →
        Q>r ∧ h=N+a+b-Q) := by
  obtain ⟨s,t',e⟩ := profile'
  have zero (h' : N+b≤h) : kills (τ^r) F₀ ↔ N+u≤h ∨ u≤a := e h' 0
  refine ⟨?_,?_,?_,?_⟩
  · rw [s]
    by_cases hz : N+b≤h
    · rw [zero hz];omega
    · omega
  · rw [s,t']
    by_cases hz : N+b≤h
    · rw [zero hz];omega
    · omega
  · intro ls lt hs ht
    have ss (l : ℕ) := (hs l).symm.trans (s l)
    have tt (l : ℕ) := (ht l).symm.trans (t' l)
    have s₁ := ss ls
    have s₂ := ss (min b (h-N))
    have t₁ := tt lt
    have t₂ := tt (min a (h-N))
    omega
  · intro full short Q hQ
    have eq (n : ℕ) := (hQ _).symm.trans (e (by omega) n)
    have e₀ := eq 0
    have e₁ := eq (N+u-h)
    have e₂ := eq (Q-r)
    omega

end Asym419
