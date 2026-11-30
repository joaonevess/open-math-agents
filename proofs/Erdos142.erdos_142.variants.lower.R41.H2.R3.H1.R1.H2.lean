import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1

open Finset Real

namespace A9E142Part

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

lemma term_le {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) / (n : ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) * log 2 / (2 : ℝ) ^ (Nat.log 2 n) := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hlog0 : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlogle : log (n:ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) * log 2 := by
    have h3 : log (n:ℝ) < log ((2:ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_lt_log hnR (by exact_mod_cast h2)
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  have h1R : (2:ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast h1
  have hl2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  exact div_le_div₀ (by positivity) hlogle (by positivity) h1R

end A9E142Part

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1.H2 := by
  intro D hD
  classical
  have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  refine ⟨2 * D / log 2 ^ 2 * 2, ?_⟩
  intro A hA
  have hsplit : ∑ n ∈ A, log (n:ℝ) / (n:ℝ) =
      ∑ n ∈ A.filter (fun n => 0 < n), log (n:ℝ) / (n:ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs with h
    · rfl
    · have : n = 0 := by omega
      subst this; simp
  rw [hsplit]
  obtain ⟨U, hU⟩ : ∃ U, U = A.filter (fun n => 0 < n) := ⟨_, rfl⟩
  rw [← hU]
  have hmemU : ∀ n ∈ U, n ∈ A ∧ 0 < n := by
    intro n hn; rw [hU, Finset.mem_filter] at hn; exact hn
  have hmaps : ∀ n ∈ U, Nat.log 2 n ∈ Finset.range (U.sup id + 1) := by
    intro n hn
    have h1 : n ≤ U.sup id := Finset.le_sup (f := id) hn
    have h2 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ j ∈ Finset.range (U.sup id + 1), ∑ n ∈ U.filter (fun n => Nat.log 2 n = j),
        log (n:ℝ) / (n:ℝ)
      ≤ ∑ j ∈ Finset.range (U.sup id + 1), 2 * D / log 2 ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        have hF : ∀ n ∈ U.filter (fun n => Nat.log 2 n = j), (n ∈ A ∧ 0 < n) ∧ Nat.log 2 n = j := by
          intro n hn
          rw [Finset.mem_filter] at hn
          exact ⟨hmemU n hn.1, hn.2⟩
        have hsub : U.filter (fun n => Nat.log 2 n = j) ⊆ A ∩ Icc 1 (2 ^ (j + 1)) := by
          intro n hn
          obtain ⟨⟨hnA, hn0⟩, hlog⟩ := hF n hn
          have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
          rw [hlog] at h2
          rw [Finset.mem_inter, Finset.mem_Icc]
          exact ⟨hnA, by omega, by omega⟩
        have hcard0 := hA (2 ^ (j + 1)) (by positivity)
        have hcardle : ((U.filter (fun n => Nat.log 2 n = j)).card : ℝ) ≤
            ((A ∩ Icc 1 (2 ^ (j + 1))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hlogN : log (((2 ^ (j + 1) : ℕ) : ℝ)) = ((j : ℝ) + 1) * log 2 := by
          push_cast
          rw [Real.log_pow]
          push_cast
          ring
        rw [hlogN] at hcard0
        obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((U.filter (fun n => Nat.log 2 n = j)).card : ℝ) :=
          ⟨_, rfl⟩
        have hc0 : 0 ≤ c := by rw [hc]; positivity
        have hcN : c * (((j : ℝ) + 1) * log 2) ^ 3 ≤ D * (2 : ℝ) ^ (j + 1) := by
          have hp : 0 ≤ (((j : ℝ) + 1) * log 2) ^ 3 := by positivity
          have hcardle' : c ≤ ((A ∩ Icc 1 (2 ^ (j + 1))).card : ℝ) := by rw [hc]; exact hcardle
          have := mul_le_mul_of_nonneg_right hcardle' hp
          push_cast at hcard0
          linarith
        calc ∑ n ∈ U.filter (fun n => Nat.log 2 n = j), log (n:ℝ) / (n:ℝ)
            ≤ ∑ n ∈ U.filter (fun n => Nat.log 2 n = j),
                ((j : ℝ) + 1) * log 2 / (2 : ℝ) ^ j := by
              apply Finset.sum_le_sum
              intro n hn
              obtain ⟨⟨_, hn0⟩, hlog⟩ := hF n hn
              have := A9E142Part.term_le hn0
              rw [hlog] at this
              exact this
          _ = c * (((j : ℝ) + 1) * log 2 / (2 : ℝ) ^ j) := by
              rw [Finset.sum_const, nsmul_eq_mul, hc]
          _ = c * (((j : ℝ) + 1) * log 2) ^ 3 / ((((j : ℝ) + 1)) ^ 2 * log 2 ^ 2 * (2 : ℝ) ^ j) := by
              field_simp
              try ring
          _ ≤ D * (2 : ℝ) ^ (j + 1) / ((((j : ℝ) + 1)) ^ 2 * log 2 ^ 2 * (2 : ℝ) ^ j) := by
              apply div_le_div_of_nonneg_right hcN (by positivity)
          _ = 2 * D / log 2 ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
              rw [pow_succ]
              field_simp
              try ring
    _ = 2 * D / log 2 ^ 2 * ∑ j ∈ Finset.range (U.sup id + 1), 1 / ((j : ℝ) + 1) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 2 * D / log 2 ^ 2 * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := A9E142Part.sum_inv_sq_le (U.sup id + 1)
        have hpos : 0 ≤ 2 / (((U.sup id + 1 : ℕ) : ℝ) + 1) := by positivity
        linarith
