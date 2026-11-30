import OMAReductions.R_Erdos50_erdos_50_R1_H1_R1

open Filter Set Topology

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R1_H1_R1.H2 := by
  intro f hf x hx hxc
  have hopen : IsOpen (closure {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n})ᶜ :=
    isClosed_closure.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxc
  refine ⟨min ε (min x (1 - x)), ?_, ?_⟩
  · have := hx.1
    have := hx.2
    simp only [gt_iff_lt, lt_min_iff]
    exact ⟨hε, by linarith, by linarith⟩
  intro c hc
  have h1 : min ε (min x (1 - x)) ≤ ε := min_le_left _ _
  have h2 : min ε (min x (1 - x)) ≤ x := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : min ε (min x (1 - x)) ≤ 1 - x := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨hc1, hc2⟩ := hc
  have hgap : ∀ a b : ℝ, x - min ε (min x (1 - x)) < a → b < x + min ε (min x (1 - x)) →
      Icc a b ∩ {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n} = ∅ := by
    intro a b ha hb
    ext r
    simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro hr hrV
    have hrb : r ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    exact hball hrb (subset_closure hrV)
  have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rcases le_total c x with hcx | hxc'
  · exact OMA.R_Erdos50_erdos_50_R1_H1_R1.density_eq_on_ratio_gap f hf hcI hxI hcx
      (hgap c x hc1 (by linarith))
  · exact (OMA.R_Erdos50_erdos_50_R1_H1_R1.density_eq_on_ratio_gap f hf hxI hcI hxc'
      (hgap x c (by linarith) hc2)).symm
