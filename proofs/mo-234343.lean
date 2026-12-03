import OMAStatements.S_mo_234343

theorem OMA.solution : type_of% @OMA.S_mo_234343.main := by
  classical
  intro V _ edge S h
  have key : ∀ v : V, Pi.single v (1 : ℝ) ∈
      Submodule.span ℝ (OMA.S_mo_234343.indicator '' {p | OMA.S_mo_234343.FromSource edge S p}) := by
    intro v
    obtain ⟨p, hp⟩ := h v
    cases hp with
    | start hv =>
      have : OMA.S_mo_234343.indicator [v] = Pi.single v 1 := by
        funext w
        by_cases hw : w = v
        · subst hw; simp [OMA.S_mo_234343.indicator]
        · simp [OMA.S_mo_234343.indicator, hw]
      rw [← this]
      exact Submodule.subset_span ⟨_, OMA.S_mo_234343.FromSource.start hv, rfl⟩
    | @extend u _ p' hp' he hnot =>
      have h1 : OMA.S_mo_234343.indicator (v :: u :: p') =
          OMA.S_mo_234343.indicator (u :: p') + Pi.single v 1 := by
        funext w
        by_cases hw : w = v
        · rw [hw]
          have h3 : ¬ (v = u ∨ v ∈ p') := by simpa using hnot
          simp [OMA.S_mo_234343.indicator, h3]
        · simp [OMA.S_mo_234343.indicator, hw]
      have h2 : Pi.single v (1:ℝ) = OMA.S_mo_234343.indicator (v :: u :: p') -
          OMA.S_mo_234343.indicator (u :: p') := by rw [h1]; ring
      rw [h2]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨_, OMA.S_mo_234343.FromSource.extend hp' he hnot, rfl⟩)
        (Submodule.subset_span ⟨_, hp', rfl⟩)
  rw [eq_top_iff]
  intro f _
  have : f = ∑ v, f v • Pi.single v (1:ℝ) := by
    funext w
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (key v)
