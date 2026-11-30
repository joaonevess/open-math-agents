import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3_H2_R2

namespace A7GM

theorem greedy {α β : Type*} [DecidableEq α] [DecidableEq β] (f1 f2 : α → β) :
    ∀ (B : Finset α), (∀ q, (B.filter (fun b => f1 b = q)).card ≤ 3) →
      (∀ q, (B.filter (fun b => f2 b = q)).card ≤ 3) →
      ∃ M : Finset α, M ⊆ B ∧ B.card ≤ 5 * M.card ∧
        Set.InjOn f1 (M : Set α) ∧ Set.InjOn f2 (M : Set α) := by
  intro B
  induction B using Finset.strongInduction with
  | H B ih =>
    intro h1 h2
    rcases B.eq_empty_or_nonempty with hB | ⟨b, hb⟩
    · refine ⟨∅, by simp, by simp [hB], by simp, by simp⟩
    · have hRB : B.filter (fun x => f1 x ≠ f1 b ∧ f2 x ≠ f2 b) ⊆ B := Finset.filter_subset _ _
      have hbR : b ∉ B.filter (fun x => f1 x ≠ f1 b ∧ f2 x ≠ f2 b) := by simp
      have hRs : B.filter (fun x => f1 x ≠ f1 b ∧ f2 x ≠ f2 b) ⊂ B :=
        Finset.ssubset_iff_subset_ne.2 ⟨hRB, fun h => hbR (by rw [h]; exact hb)⟩
      obtain ⟨M, hMR, hcard, i1, i2⟩ := ih _ hRs
        (fun q => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hRB)) (h1 q))
        (fun q => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hRB)) (h2 q))
      have hbM : b ∉ M := fun h => hbR (hMR h)
      refine ⟨insert b M, Finset.insert_subset hb (hMR.trans hRB), ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hbM]
        have hsplit : (B.filter (fun x => f1 x ≠ f1 b ∧ f2 x ≠ f2 b)).card +
            (B.filter (fun x => ¬ (f1 x ≠ f1 b ∧ f2 x ≠ f2 b))).card = B.card :=
          Finset.card_filter_add_card_filter_not _
        have hsub : B.filter (fun x => ¬ (f1 x ≠ f1 b ∧ f2 x ≠ f2 b)) ⊆
            B.filter (fun x => f1 x = f1 b) ∪ B.filter (fun x => f2 x = f2 b) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
          tauto
        have hint : 1 ≤ (B.filter (fun x => f1 x = f1 b) ∩ B.filter (fun x => f2 x = f2 b)).card :=
          Finset.card_pos.2 ⟨b, by simp [hb]⟩
        have hu := Finset.card_union_add_card_inter (B.filter (fun x => f1 x = f1 b))
          (B.filter (fun x => f2 x = f2 b))
        have hs := Finset.card_le_card hsub
        have e1 := h1 (f1 b)
        have e2 := h2 (f2 b)
        omega
      · rw [Finset.coe_insert, Set.injOn_insert (by exact_mod_cast hbM)]
        refine ⟨i1, ?_⟩
        rintro ⟨x, hx, hfx⟩
        exact (Finset.mem_filter.1 (hMR hx)).2.1 hfx
      · rw [Finset.coe_insert, Set.injOn_insert (by exact_mod_cast hbM)]
        refine ⟨i2, ?_⟩
        rintro ⟨x, hx, hfx⟩
        exact (Finset.mem_filter.1 (hMR hx)).2.2 hfx

end A7GM

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R2.H1 := by
  intro B f1 f2 h1 h2
  classical
  exact A7GM.greedy f1 f2 B (fun q => by convert h1 q) (fun q => by convert h2 q)
