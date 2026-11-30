import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1
import Mathlib

namespace A8E359R1

theorem bridge (A : ℕ → ℕ)
    (h : ∀ M : ℕ, 1 ≤ M → ∃ K₀ : ℕ, ∀ k ≥ K₀,
      |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| * (M : ℝ) ≤
        (k : ℝ) * Real.log (k : ℝ)) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ ↦ (A k : ℝ))
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, 1 ≤ M ∧ 1 ≤ c * M := by
    refine ⟨⌈1 / c⌉₊ + 1, by omega, ?_⟩
    have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (1 : ℝ) ≤ c * (⌈1 / c⌉₊ : ℝ) := by
      rw [div_le_iff₀ hc] at h1
      linarith
    push_cast
    nlinarith
  obtain ⟨K₀, hK⟩ := h M hM1
  filter_upwards [Filter.eventually_ge_atTop (max K₀ 3)] with k hk
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hL : 1 < Real.log k := by
    rw [Real.lt_log_iff_exp_lt hkpos]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hLL : 0 < Real.log (Real.log k) := Real.log_pos hL
  have hkL : 0 < (k : ℝ) * Real.log k := by positivity
  have key := hK k (le_of_max_le_left hk)
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_pos (div_pos hkL hLL)]
  have e : (A k : ℝ) - k * Real.log k / Real.log (Real.log k) =
      ((A k : ℝ) * Real.log (Real.log k) - k * Real.log k) / Real.log (Real.log k) := by
    field_simp
  rw [e, abs_div, abs_of_pos hLL, div_le_iff₀ hLL]
  have e2 : c * ((k : ℝ) * Real.log k / Real.log (Real.log k)) * Real.log (Real.log k) =
      c * ((k : ℝ) * Real.log k) := by
    field_simp
  rw [e2]
  have hx := abs_nonneg ((A k : ℝ) * Real.log (Real.log k) - k * Real.log k)
  nlinarith [mul_le_mul_of_nonneg_left hM2 hx, mul_le_mul_of_nonneg_left key hc.le]

end A8E359R1

theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1.H1 := by
  intro h2 A hA
  obtain ⟨hA0, hmono, hleast⟩ := hA
  apply A8E359R1.bridge A
  apply h2 A hA0 hmono
  intro j
  obtain ⟨⟨_, hnot⟩, hlow⟩ := hleast j
  refine ⟨fun a b hab hbj => hnot a b ?_, fun m hm1 hm2 => ?_⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_Iic]
    omega
  · by_contra hne
    push_neg at hne
    have hle : A (j + 1) ≤ m := by
      apply hlow
      refine ⟨hm1, fun a b hsub => ?_⟩
      by_cases hab : a ≤ b
      · have hb : b ∈ Finset.Iic j := hsub (Finset.mem_Icc.2 ⟨hab, le_rfl⟩)
        rw [Finset.mem_Iic] at hb
        exact hne a b hab hb
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        omega
    omega
