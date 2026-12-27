import PFMatch
import DRBase
namespace SmithJet.Pf
open Finset PowerSeries
noncomputable section
variable {k : Type} [Field k] {N n r : ℕ} {a : ℕ → ℕ} {D : ℕ → ℕ → k⟦X⟧}

def Close (N n : ℕ) (a : ℕ → ℕ) (D : ℕ → ℕ → k⟦X⟧) : Prop :=
  ∀ i j, i<j → j<n → X^N ∣ D i j-form X a i j

theorem at_pair (d : Close N n a D) (i : ℕ) (hi : 2*i+1<n) (h : a i<N) :
    ∃ u, constantCoeff k u=1 ∧ D (2*i) (2*i+1)=X^a i*u := by
  obtain ⟨v,hv⟩ := d (2*i) (2*i+1) (by omega) hi
  rw [on_pair] at hv
  exact ⟨1+X^(N-a i)*v,by simp [zero_pow (show N-a i≠0 by omega)],
    by rw [mul_add,mul_one,←mul_assoc,←pow_add,Nat.add_sub_of_le h.le]; exact sub_eq_iff_eq_add'.mp hv⟩

theorem product_good (d : Close N n a D) (size : 2*r≤n) (vis : ∀ i<r, a i<N)
    {s : Finset ℕ} (sub : s ⊆ range r) :
    ∃ u, constantCoeff k u=1 ∧
      (∏ e ∈ mates s,D e.1 e.2)=X^(∑ i ∈ s,a i)*u := by
  choose! u hu hv using (fun i (hi : i ∈ s) => at_pair d i
    (by have := mem_range.mp (sub hi);omega) (vis i (mem_range.mp (sub hi))))
  refine ⟨∏ i ∈ s,u i,?_,?_⟩
  · rw [map_prod,prod_eq_one hu]
  rw [mates,prod_image pair_inj.injOn,←prod_pow_eq_pow_sum,←prod_mul_distrib]
  exact prod_congr rfl hv

theorem vanishing (d : Close N n a D) (size : 2*r≤n) (vis : ∀ i<r, a i<N)
    {E : Finset Ed} (h : E ∈ matchings r (twice (range r))) (ne : E ≠ mates (range r)) :
    X^(pref a r + 1) ∣ weight D E := by
  obtain ⟨ce,_,endE,sorted⟩ := matching.mp h
  let G := E.filter packed
  have gsub : G ⊆ E := filter_subset _ _
  have hg := mates_id (E:=G) (fun _ h => (mem_filter.mp h).2)
  let s := indicesOf G
  have cs : s.card=G.card := (card_mates s).symm.trans (congrArg Finset.card hg)
  have sub : s ⊆ range r := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    apply mem_twice.mp
    rw [←endE]
    exact mem_union_left _ (mem_image_of_mem _ (gsub he))
  have g_lt : G.card < r := by
    by_contra! hn
    have eq : s=range r := eq_of_subset_of_card_le sub (by rw [card_range,cs];exact hn)
    have eg : G=E := eq_of_subset_of_card_le gsub (ce.trans_le hn)
    exact ne (eg.symm.trans (hg.symm.trans (congrArg mates eq)))
  have bound : pref a r+1 ≤ (E \ G).card*N + ∑ i ∈ s,a i := by
    have card : (E \ G).card=(range r \ s).card := by
      have := card_sdiff_add_card_eq_card gsub
      have h' := card_sdiff_add_card_eq_card sub
      rw [card_range] at h';omega
    have pos : (range r \ s).Nonempty := card_pos.mp (by
      have h' := card_sdiff_add_card_eq_card sub
      rw [card_range] at h';omega)
    have lt : (∑ i ∈ range r \ s,a i) < ∑ _i ∈ range r \ s,N :=
      sum_lt_sum_of_nonempty pos (fun i hi => vis i (mem_range.mp (mem_sdiff.mp hi).1))
    rw [sum_const,smul_eq_mul] at lt
    unfold pref
    rw [←sum_sdiff sub,card]
    omega
  have bad : X^((E \ G).card*N) ∣ ∏ e ∈ E \ G,D e.1 e.2 := by
    rw [mul_comm,pow_mul,←prod_const]
    apply prod_dvd_prod_of_dvd
    intro e he
    obtain ⟨p,q⟩ := mem_sdiff.mp he
    have bad : ¬ packed e := fun b => q (mem_filter.mpr ⟨p,b⟩)
    have hl : e.2/2 ∈ range r := mem_twice.mp (endE ▸
      (show e.2 ∈ ends E from mem_union_right _ (mem_image_of_mem _ p)))
    have near := d e.1 e.2 (sorted e p) (by have := mem_range.mp hl;omega)
    rwa [off_pair X a e (sorted e p) bad,sub_zero] at near
  have good : X^(∑ i ∈ s,a i) ∣ ∏ e ∈ G,D e.1 e.2 := by
    obtain ⟨u,_,h⟩ := product_good d size vis sub
    rw [show mates s=G from hg] at h
    exact ⟨u,h⟩
  apply dvd_mul_of_dvd_right
  rw [←prod_sdiff gsub]
  exact dvd_trans (pow_dvd_pow _ bound) (by rw [pow_add]; exact mul_dvd_mul bad good)
end
end SmithJet.Pf
