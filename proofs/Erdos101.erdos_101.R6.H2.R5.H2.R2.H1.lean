import OMAReductions.R_Erdos101_erdos_101_R6_H2_R5_H2_R2

namespace A7CS

set_option maxHeartbeats 1000000 in
theorem focal {α β : Type*} [DecidableEq α] [DecidableEq β] (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (hn : 0 < n) (AL : Finset α) (AR : Finset β) (E : Finset (α × β)) (hE : E ⊆ AL ×ˢ AR)
    (hAR : AR.card ≤ n) (hAL : 2 * δ * (n:ℝ) ≤ (AL.card : ℝ))
    (hdeg : ∀ a ∈ AL, 2 * δ * (n:ℝ) ≤ ((E.filter (fun e => e.1 = a)).card : ℝ)) :
    ∃ a0 ∈ AL, 2 * δ * (n:ℝ) ≤ ((AR.filter (fun b => (a0, b) ∈ E)).card : ℝ) ∧
      4 * δ ^ 2 * (n:ℝ) * (AL.card : ℝ) ≤
        ((E.filter (fun e => e.2 ∈ AR.filter (fun b => (a0, b) ∈ E))).card : ℝ) := by
  have memE : ∀ e ∈ E, e.1 ∈ AL ∧ e.2 ∈ AR := fun e he => Finset.mem_product.1 (hE he)
  have hNL : ∀ a, (AR.filter (fun b => (a, b) ∈ E)).card = (E.filter (fun e => e.1 = a)).card := by
    intro a
    apply Finset.card_nbij' (fun b => (a, b)) Prod.snd
    · intro b hb
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).2, rfl⟩
    · intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
      subst he2
      exact Finset.mem_filter.2 ⟨(memE e he1).2, he1⟩
    · intro b _
      rfl
    · intro e he
      exact Prod.ext (Finset.mem_filter.1 he).2.symm rfl
  have hNR : ∀ b, (AL.filter (fun a => (a, b) ∈ E)).card = (E.filter (fun e => e.2 = b)).card := by
    intro b
    apply Finset.card_nbij' (fun a => (a, b)) Prod.fst
    · intro a ha
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).2, rfl⟩
    · intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
      subst he2
      exact Finset.mem_filter.2 ⟨(memE e he1).1, he1⟩
    · intro a _
      rfl
    · intro e he
      exact Prod.ext rfl (Finset.mem_filter.1 he).2.symm
  have hX : ∀ a, (E.filter (fun e => e.2 ∈ AR.filter (fun b => (a, b) ∈ E))).card =
      ∑ b ∈ AR, if (a, b) ∈ E then (E.filter (fun e => e.2 = b)).card else 0 := by
    intro a
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := AR.filter (fun b => (a, b) ∈ E))
      (by intro e he; exact (Finset.mem_filter.1 he).2), ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro e _
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact hb
  have hRsum : ∑ b ∈ AR, (E.filter (fun e => e.2 = b)).card = E.card :=
    (Finset.card_eq_sum_card_fiberwise (by intro e he; exact (memE e he).2)).symm
  have hLsum : ∑ a ∈ AL, (E.filter (fun e => e.1 = a)).card = E.card :=
    (Finset.card_eq_sum_card_fiberwise (by intro e he; exact (memE e he).1)).symm
  have hiv : ∑ a ∈ AL, (E.filter (fun e => e.2 ∈ AR.filter (fun b => (a, b) ∈ E))).card =
      ∑ b ∈ AR, (E.filter (fun e => e.2 = b)).card ^ 2 := by
    rw [Finset.sum_congr rfl (fun a _ => hX a), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hNR b, sq]
  have hALpos : (0:ℝ) < AL.card := lt_of_lt_of_le (by positivity) hAL
  have hALne : AL.Nonempty := Finset.card_pos.1 (by exact_mod_cast hALpos)
  have hEc : (AL.card : ℝ) * (2 * δ * n) ≤ E.card := by
    have h1 := Finset.sum_le_sum hdeg
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ((∑ a ∈ AL, (E.filter (fun e => e.1 = a)).card : ℕ) : ℝ) = E.card := by
      exact_mod_cast hLsum
    push_cast at h2
    linarith
  have hcs : ((E.card : ℝ)) ^ 2 ≤
      (AR.card : ℝ) * ∑ b ∈ AR, ((E.filter (fun e => e.2 = b)).card : ℝ) ^ 2 := by
    have h2 : ((∑ b ∈ AR, (E.filter (fun e => e.2 = b)).card : ℕ) : ℝ) = E.card := by
      exact_mod_cast hRsum
    push_cast at h2
    rw [← h2]
    exact sq_sum_le_card_mul_sum_sq
  have hSX : ∑ a ∈ AL, ((E.filter (fun e => e.2 ∈ AR.filter (fun b => (a, b) ∈ E))).card : ℝ) =
      ∑ b ∈ AR, ((E.filter (fun e => e.2 = b)).card : ℝ) ^ 2 := by
    exact_mod_cast hiv
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hARn : (AR.card : ℝ) ≤ n := by exact_mod_cast hAR
  have hsq_nonneg : 0 ≤ ∑ b ∈ AR, ((E.filter (fun e => e.2 = b)).card : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun b _ => sq_nonneg _)
  have key : (AL.card : ℝ) * (4 * δ ^ 2 * n * AL.card) ≤
      ∑ a ∈ AL, ((E.filter (fun e => e.2 ∈ AR.filter (fun b => (a, b) ∈ E))).card : ℝ) := by
    have h0 : 0 ≤ (AL.card : ℝ) * (2 * δ * n) := by positivity
    have hE2 : ((AL.card : ℝ) * (2 * δ * n)) ^ 2 ≤ (E.card : ℝ) ^ 2 := pow_le_pow_left₀ h0 hEc 2
    have hm := mul_le_mul_of_nonneg_right hARn hsq_nonneg
    have heq : (n:ℝ) * ((AL.card : ℝ) * (4 * δ ^ 2 * n * AL.card)) =
        ((AL.card : ℝ) * (2 * δ * n)) ^ 2 := by ring
    have : (n:ℝ) * ((AL.card : ℝ) * (4 * δ ^ 2 * n * AL.card)) ≤
        n * ∑ a ∈ AL, ((E.filter (fun e => e.2 ∈ AR.filter (fun b => (a, b) ∈ E))).card : ℝ) := by
      rw [hSX]
      linarith
    exact le_of_mul_le_mul_left this hnR
  have hex : ∃ a0 ∈ AL, 4 * δ ^ 2 * (n:ℝ) * (AL.card : ℝ) ≤
      ((E.filter (fun e => e.2 ∈ AR.filter (fun b => (a0, b) ∈ E))).card : ℝ) := by
    apply Finset.exists_le_of_sum_le hALne
    rw [Finset.sum_const, nsmul_eq_mul]
    exact key
  obtain ⟨a0, ha0, hle⟩ := hex
  refine ⟨a0, ha0, ?_, hle⟩
  rw [hNL a0]
  exact hdeg a0 ha0

end A7CS

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R5_H2_R2.H1 := by
  intro δ hδ n hn AL AR E hE hAR hAL hdeg
  classical
  obtain ⟨a0, ha0, h1, h2⟩ := A7CS.focal δ hδ n hn AL AR E hE hAR hAL
    (fun a ha => by convert hdeg a ha)
  refine ⟨a0, ha0, ?_⟩
  dsimp only
  exact ⟨by convert h1, by convert h2⟩
