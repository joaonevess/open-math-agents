import OMAReductions.R_Erdos657_erdos_657_R2

open Filter Asymptotics EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos657_erdos_657_R2.H1 := by
  intro h
  choose N hN using h
  let f : ℕ → ℕ := fun n => ((Finset.range (n + 1)).filter (fun K => N K ≤ n)).sup id
  refine ⟨fun n => (f n : ℝ), ?_, ?_⟩
  · rw [tendsto_natCast_atTop_iff, Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨max M (N M), fun n hn => ?_⟩
    have hmem : M ∈ (Finset.range (n + 1)).filter (fun K => N K ≤ n) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, le_trans (le_max_right _ _) hn⟩
    exact Finset.le_sup (f := id) hmem
  · intro n A hA hiso
    show (f n : ℝ) * (n : ℝ) ≤ (distinctDistances A : ℝ)
    by_cases hne : ((Finset.range (n + 1)).filter (fun K => N K ≤ n)).Nonempty
    · obtain ⟨K, hK, hKeq⟩ := Finset.exists_mem_eq_sup _ hne id
      have hfK : f n = K := hKeq
      rw [hfK]
      have := hN K n (Finset.mem_filter.1 hK).2 A hA hiso
      exact_mod_cast this
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hf0 : f n = 0 := by
        show ((Finset.range (n + 1)).filter (fun K => N K ≤ n)).sup id = 0
        rw [hne]
        rfl
      rw [hf0]
      simp
