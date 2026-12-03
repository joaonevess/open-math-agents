import OMAStatements.S_arxiv_2503_02225

namespace ZetaAux

theorem key (r δ : ℕ → ℝ) (g N m : ℝ) (T : ℕ) (hg : 1 < g)
    (hrec : ∀ t < T, r t ≤ g * δ t - δ (t + 1) + N)
    (hm : ∀ t < T, m ≤ r t) :
    ∀ k ≤ T, (m - N) * ∑ t ∈ Finset.range k, g ^ t ≤ g ^ k * δ 0 - δ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have h1 := hrec k (by omega)
    have h2 := hm k (by omega)
    have hsum : ∑ t ∈ Finset.range (k+1), g ^ t = g * ∑ t ∈ Finset.range k, g ^ t + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp [pow_succ, mul_comm]
    rw [hsum, pow_succ]
    have h3 : g * ((m - N) * ∑ t ∈ Finset.range k, g ^ t) ≤ g * (g ^ k * δ 0 - δ k) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    linarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_02225.main := by
  intro r δ g N T hT hr hδ hg hN hrec
  set m := (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') r with hmdef
  have hm : ∀ t < T, m ≤ r t := fun t ht => Finset.inf'_le r (Finset.mem_range.mpr ht)
  have hk := ZetaAux.key r δ g N m T hg hrec hm T le_rfl
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hS : (T:ℝ) ≤ ∑ t ∈ Finset.range T, g ^ t := by
    have h1 : ∀ t ∈ Finset.range T, (1:ℝ) ≤ g ^ t := fun t _ => one_le_pow₀ hg.le
    calc (T:ℝ) = ∑ t ∈ Finset.range T, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum h1
  have hδT := hδ T
  have hδ0 := hδ 0
  have hmN : m - N ≤ g ^ T / T * δ 0 := by
    rcases le_or_gt (m - N) 0 with h | h
    · have : 0 ≤ g ^ T / T * δ 0 :=
        mul_nonneg (div_nonneg (pow_nonneg (by linarith) _) hTpos.le) hδ0
      linarith
    · have h4 := mul_le_mul_of_nonneg_left hS h.le
      have h3 : (m - N) * T ≤ g ^ T * δ 0 := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hTpos]
      linarith
  linarith
