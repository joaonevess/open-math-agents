import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1

namespace A9E142Sum

lemma sum_inv_sq_le (J : ℕ) :
    ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((J : ℝ) + 1) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have h1 : 1 / ((J : ℝ) + 1) ^ 2 ≤ 2 / ((J : ℝ) + 1) - 2 / (((J + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

lemma inv_le_of_log {n j : ℕ} (hn : 0 < n) (hj : Nat.log 2 n = j) :
    (n : ℝ)⁻¹ ≤ 1 / (2 : ℝ) ^ j := by
  have h1 : 2 ^ j ≤ n := hj ▸ Nat.pow_log_le_self 2 hn.ne'
  have h1R : (2 : ℝ) ^ j ≤ n := by exact_mod_cast h1
  rw [one_div]
  exact inv_anti₀ (by positivity) h1R

end A9E142Sum

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1.H2 := by
  intro A C hA
  classical
  have hC : 0 ≤ C := by
    have h := hA 0 ∅ (by simp) (by simp)
    simpa using h
  refine summable_of_sum_le (c := 4 * C) (fun n => ?_) (fun u => ?_)
  · simp only [Pi.zero_apply, Set.indicator]
    split_ifs <;> positivity
  · skip
    have hsplit : ∑ x ∈ u, A.indicator (fun x : ℕ => (x : ℝ)⁻¹) x =
        ∑ x ∈ u.filter (fun x => x ∈ A ∧ 0 < x), (x : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ A
      · by_cases h0 : 0 < x
        · simp [Set.indicator, hx, h0]
        · have : x = 0 := by omega
          subst this; simp
      · simp [Set.indicator, hx]
    rw [hsplit]
    obtain ⟨U, hU⟩ : ∃ U, U = u.filter (fun x => x ∈ A ∧ 0 < x) := ⟨_, rfl⟩
    rw [← hU]
    have hmemU : ∀ n ∈ U, n ∈ A ∧ 0 < n := by
      intro n hn; rw [hU, Finset.mem_filter] at hn; exact hn.2
    have hmaps : ∀ n ∈ U, Nat.log 2 n ∈ Finset.range (U.sup id + 1) := by
      intro n hn
      have h1 : n ≤ U.sup id := Finset.le_sup (f := id) hn
      have h2 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
      simp only [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ j ∈ Finset.range (U.sup id + 1), ∑ n ∈ U.filter (fun n => Nat.log 2 n = j), (n : ℝ)⁻¹
        ≤ ∑ j ∈ Finset.range (U.sup id + 1), 2 * C * (1 / ((j : ℝ) + 1) ^ 2) := by
          apply Finset.sum_le_sum
          intro j _
          have hF : ∀ n ∈ U.filter (fun n => Nat.log 2 n = j), (n ∈ A ∧ 0 < n) ∧ Nat.log 2 n = j := by
            intro n hn
            rw [Finset.mem_filter] at hn
            exact ⟨hmemU n hn.1, hn.2⟩
          have hsub : U.filter (fun n => Nat.log 2 n = j) ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
            intro n hn
            obtain ⟨⟨_, hn0⟩, hlog⟩ := hF n hn
            have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
            rw [hlog] at h2
            simp only [Finset.mem_Icc]; omega
          have hsubA : ((U.filter (fun n => Nat.log 2 n = j) : Finset ℕ) : Set ℕ) ⊆ A := by
            intro n hn
            exact (hF n (Finset.mem_coe.mp hn)).1.1
          have hcard := hA (j + 1) _ hsub hsubA
          calc ∑ n ∈ U.filter (fun n => Nat.log 2 n = j), (n : ℝ)⁻¹
              ≤ ∑ n ∈ U.filter (fun n => Nat.log 2 n = j), 1 / (2 : ℝ) ^ j := by
                apply Finset.sum_le_sum
                intro n hn
                obtain ⟨⟨_, hn0⟩, hlog⟩ := hF n hn
                exact A9E142Sum.inv_le_of_log hn0 hlog
            _ = ((U.filter (fun n => Nat.log 2 n = j)).card : ℝ) * (1 / (2 : ℝ) ^ j) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ C * (2 : ℝ) ^ (j + 1) / (((j + 1 : ℕ) : ℝ) + 1) ^ 2 * (1 / (2 : ℝ) ^ j) := by
                gcongr
            _ = 2 * C / ((j : ℝ) + 2) ^ 2 := by
                push_cast
                field_simp
                try ring
            _ ≤ 2 * C * (1 / ((j : ℝ) + 1) ^ 2) := by
                rw [mul_one_div]
                apply div_le_div_of_nonneg_left (by linarith) (by positivity)
                have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
                nlinarith
      _ = 2 * C * ∑ j ∈ Finset.range (U.sup id + 1), 1 / ((j : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 2 * C * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have := A9E142Sum.sum_inv_sq_le (U.sup id + 1)
          have hpos : 0 ≤ 2 / (((U.sup id + 1 : ℕ) : ℝ) + 1) := by positivity
          linarith
      _ = 4 * C := by ring
