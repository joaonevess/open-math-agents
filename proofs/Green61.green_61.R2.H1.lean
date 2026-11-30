import OMAReductions.R_Green61_green_61_R2

open scoped Pointwise Topology
open Filter

theorem OMA.solution : OMA.R_Green61_green_61_R2.H1 := by
  intro h
  have hex : ∀ n : ℕ, ∃ k : ℕ, ∃ A : Finset ℕ,
      (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A ∧ A.card = k := by
    intro n
    refine ⟨_, insert 0 ((Finset.Icc 1 n).image (· ^ 2)), ?_, rfl⟩
    intro x hx
    rw [Finset.mem_add]
    exact ⟨0, Finset.mem_insert_self _ _, x, Finset.mem_insert_of_mem hx, zero_add x⟩
  let m : ℕ → ℕ := fun n => sInf {k | ∃ A : Finset ℕ,
    (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A ∧ A.card = k}
  have hm_mem : ∀ n, ∃ A : Finset ℕ, (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A ∧ A.card = m n :=
    fun n => Nat.sInf_mem (hex n)
  have hm_le : ∀ n (A : Finset ℕ), (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → m n ≤ A.card :=
    fun n A hA => Nat.sInf_le ⟨A, hA, rfl⟩
  have hne : ∀ n, 1 ≤ n → ∀ A : Finset ℕ, (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A →
      1 ≤ A.card := by
    intro n hn A hA
    have h1 : 1 ∈ (Finset.Icc 1 n).image (· ^ 2) :=
      Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_refl 1, hn⟩, by norm_num⟩
    obtain ⟨a, ha, -, -, -⟩ := Finset.mem_add.1 (hA h1)
    exact Finset.card_pos.2 ⟨a, ha⟩
  have hm1 : ∀ n, 1 ≤ n → 1 ≤ m n := by
    intro n hn
    obtain ⟨A, hA, hc⟩ := hm_mem n
    rw [← hc]; exact hne n hn A hA
  refine ⟨fun n => max 0 (1 - Real.log (m n) / Real.log n), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set j : ℕ := ⌈1 / ε⌉₊ with hjdef
    have hjε : 1 < ((j : ℝ) + 1) * ε := by
      have h1 : 1 / ε ≤ (j : ℝ) := Nat.le_ceil _
      have h3 : 1 / ε * ε = 1 := by field_simp
      nlinarith
    obtain ⟨N₀, hN₀⟩ := h j
    refine ⟨max N₀ 2, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨A, hA, hc⟩ := hm_mem n
    have hcore := hN₀ n (le_trans (le_max_left _ _) hn) A hA
    rw [hc] at hcore
    have hmr : (1 : ℝ) ≤ m n := by exact_mod_cast hm1 n (by omega)
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have ha : 0 < Real.log n := Real.log_pos (by linarith)
    have hcorer : (n : ℝ) ^ j ≤ (m n : ℝ) ^ (j + 1) := by exact_mod_cast hcore
    have hl := Real.log_le_log (by positivity) hcorer
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    have hbound : 1 - Real.log (m n) / Real.log n ≤ 1 / ((j : ℝ) + 1) := by
      have hden : 0 < ((j : ℝ) + 1) * Real.log n := by positivity
      apply le_of_mul_le_mul_right _ hden
      have e1 : (1 - Real.log (m n) / Real.log n) * (((j : ℝ) + 1) * Real.log n)
          = ((j : ℝ) + 1) * Real.log n - ((j : ℝ) + 1) * Real.log (m n) := by field_simp
      have e2 : 1 / ((j : ℝ) + 1) * (((j : ℝ) + 1) * Real.log n) = Real.log n := by field_simp
      rw [e1, e2]
      linarith
    have hlt : 1 / ((j : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact max_lt hε (lt_of_le_of_lt hbound hlt)
  · intro n hn A hA
    have hcard : (1 : ℝ) ≤ A.card := by exact_mod_cast hne n hn A hA
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have : n = 1 := by omega
      subst this
      simp only [Nat.cast_one, Real.one_rpow]
      exact hcard
    · have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hge
      have ha : 0 < Real.log n := Real.log_pos (by linarith)
      have hmpos : (0 : ℝ) < m n := by exact_mod_cast hm1 n hn
      have hmle : (m n : ℝ) ≤ A.card := by exact_mod_cast hm_le n A hA
      have hexp : 1 - max 0 (1 - Real.log (m n) / Real.log n) ≤ Real.log (m n) / Real.log n := by
        have := le_max_right 0 (1 - Real.log (m n) / Real.log n)
        linarith
      calc (n : ℝ) ^ (1 - max 0 (1 - Real.log (m n) / Real.log n))
          ≤ (n : ℝ) ^ (Real.log (m n) / Real.log n) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        _ = (m n : ℝ) := by
            rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ ha.ne', Real.exp_log hmpos]
        _ ≤ A.card := hmle
