import OMAStatements.S_mo_278070

namespace ZetaAux

open OMA.S_mo_278070

open scoped Classical in
noncomputable def phi (S : Set ℕ) : ENNReal := if S.Nonempty then 1 else 0

lemma phi_of_nonempty (S : Set ℕ) (h : S.Nonempty) : phi S = 1 := by simp [phi, h]

lemma phi_of_empty (S : Set ℕ) (h : ¬ S.Nonempty) : phi S = 0 := by simp [phi, h]

lemma phi_empty : phi ∅ = 0 := by simp [phi]

lemma phi_mono (S T : Set ℕ) (h : S ⊆ T) : phi S ≤ phi T := by
  by_cases hS : S.Nonempty
  · simp [phi, hS, hS.mono h]
  · simp [phi, hS]

lemma phi_union (S T : Set ℕ) : phi (S ∪ T) ≤ phi S + phi T := by
  by_cases hS : S.Nonempty
  · have : phi (S ∪ T) ≤ 1 := by unfold phi; split_ifs <;> simp
    calc phi (S ∪ T) ≤ 1 := this
      _ = phi S := by simp [phi, hS]
      _ ≤ phi S + phi T := le_self_add
  · by_cases hT : T.Nonempty
    · have : phi (S ∪ T) ≤ 1 := by unfold phi; split_ifs <;> simp
      calc phi (S ∪ T) ≤ 1 := this
        _ = phi T := by simp [phi, hT]
        _ ≤ phi S + phi T := le_add_self
    · have hS' := Set.not_nonempty_iff_eq_empty.1 hS
      have hT' := Set.not_nonempty_iff_eq_empty.1 hT
      simp [hS', hT', phi]

lemma phi_lsc (S : Set ℕ) : phi S = ⨆ n : ℕ, phi (S ∩ Set.Iic n) := by
  by_cases hS : S.Nonempty
  · obtain ⟨k, hk⟩ := hS
    apply le_antisymm
    · have h1 : phi S = 1 := phi_of_nonempty S ⟨k, hk⟩
      have h2 : phi (S ∩ Set.Iic k) = 1 := by
        exact phi_of_nonempty _ ⟨k, hk, le_refl k⟩
      rw [h1, ← h2]
      exact le_iSup (fun n => phi (S ∩ Set.Iic n)) k
    · exact iSup_le fun n => phi_mono _ _ Set.inter_subset_left
  · have hS' := Set.not_nonempty_iff_eq_empty.1 hS
    simp [hS', phi]

lemma tail_univ : tailNorm phi Set.univ = 1 := by
  have : ∀ n : ℕ, phi (Set.univ \ Set.Iic n) = 1 := by
    intro n
    exact phi_of_nonempty _ ⟨n + 1, by simp⟩
  simp [tailNorm, this]

lemma tail_one (B : Set ℕ) (hB : ∀ n, (B \ Set.Iic n).Nonempty) : tailNorm phi B = 1 := by
  have h1 : ∀ n : ℕ, phi (B \ Set.Iic n) = 1 := fun n => phi_of_nonempty _ (hB n)
  simp [tailNorm, h1]

lemma tail_zero (B : Set ℕ) (n : ℕ) (hn : ¬ (B \ Set.Iic n).Nonempty) : tailNorm phi B = 0 :=
  le_antisymm ((iInf_le _ n).trans (le_of_eq (phi_of_empty _ hn))) bot_le

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278070.main) := by
  intro h
  have ht := ZetaAux.tail_univ
  have hphiu : ZetaAux.phi Set.univ = 1 :=
    ZetaAux.phi_of_nonempty _ Set.univ_nonempty
  obtain ⟨B, -, hB0, hB1⟩ := h ZetaAux.phi ZetaAux.phi_empty ZetaAux.phi_mono
    ZetaAux.phi_union ZetaAux.phi_lsc Set.univ (by rw [ht]; exact one_pos)
    (by rw [ht, hphiu]) (by rw [hphiu]; exact ENNReal.one_lt_top)
  rw [ht] at hB1
  by_cases hB : ∀ n, (B \ Set.Iic n).Nonempty
  · rw [ZetaAux.tail_one B hB] at hB1
    exact lt_irrefl _ hB1
  · rw [not_forall] at hB
    obtain ⟨n, hn⟩ := hB
    rw [ZetaAux.tail_zero B n hn] at hB0
    exact lt_irrefl _ hB0
