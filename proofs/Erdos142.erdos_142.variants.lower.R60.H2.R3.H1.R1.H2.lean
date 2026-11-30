import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R1

open Real

namespace A9E142Tail

lemma pow_identity (d : ℝ) (i : ℕ) :
    ((2:ℝ) ^ (i + 1)) ^ (d / 2) =
      (2:ℝ) ^ (d / 2) * ((2:ℝ) ^ (-(d / 2))) ^ i * ((2:ℝ) ^ i) ^ d := by
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  have h2' : (0:ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast (2:ℝ) (i + 1), ← Real.rpow_natCast (2:ℝ) i,
    ← Real.rpow_mul h2, ← Real.rpow_mul h2, ← Real.rpow_mul_natCast h2,
    ← Real.rpow_add h2', ← Real.rpow_add h2']
  congr 1
  push_cast
  ring

lemma low_term {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : ¬ 1 ≤ log (n:ℝ)) :
    log (n:ℝ) ^ (d / 2) / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h0
    have hl0 : 0 ≤ log (n:ℝ) := Real.log_nonneg hn1
    have hl1 : log (n:ℝ) ≤ 1 := by push_neg at hn; linarith
    have hp : log (n:ℝ) ^ (d / 2) ≤ 1 := Real.rpow_le_one hl0 hl1 (by linarith)
    rw [div_le_one (by linarith)]
    linarith

lemma low_small {n : ℕ} (hn : ¬ 1 ≤ log (n:ℝ)) : n < 3 := by
  by_contra h
  push_neg at h
  apply hn
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast h
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith)

end A9E142Tail

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R1.H2 := by
  intro d B hd hB
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2:ℝ) ^ (-(d / 2)) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum : Summable (fun i : ℕ => r ^ i) := summable_geometric_of_lt_one hr0 hr1
  have hr1' : 0 < 1 - r := by linarith
  refine ⟨3 + B * 2 ^ (d / 2) * (1 - r)⁻¹, by positivity, ?_⟩
  intro A htail
  rw [← Finset.sum_filter_add_sum_filter_not A (fun n : ℕ => 1 ≤ log (n:ℝ))]
  have hlow : ∑ n ∈ A.filter (fun n : ℕ => ¬ 1 ≤ log (n:ℝ)), log (n:ℝ) ^ (d / 2) / n ≤ 3 := by
    have hsub : A.filter (fun n : ℕ => ¬ 1 ≤ log (n:ℝ)) ⊆ Finset.range 3 := by
      intro n hn
      rw [Finset.mem_filter] at hn
      exact Finset.mem_range.mpr (A9E142Tail.low_small hn.2)
    calc ∑ n ∈ A.filter (fun n : ℕ => ¬ 1 ≤ log (n:ℝ)), log (n:ℝ) ^ (d / 2) / n
        ≤ ∑ n ∈ A.filter (fun n : ℕ => ¬ 1 ≤ log (n:ℝ)), (1:ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_filter] at hn
          exact A9E142Tail.low_term hd hn.2
      _ = ((A.filter (fun n : ℕ => ¬ 1 ≤ log (n:ℝ))).card : ℝ) := by simp
      _ ≤ 3 := by
          have := Finset.card_le_card hsub
          simp only [Finset.card_range] at this
          exact_mod_cast this
  have hhigh : ∑ n ∈ A.filter (fun n : ℕ => 1 ≤ log (n:ℝ)), log (n:ℝ) ^ (d / 2) / n ≤
      B * 2 ^ (d / 2) * (1 - r)⁻¹ := by
    obtain ⟨H, hH⟩ : ∃ H, H = A.filter (fun n : ℕ => 1 ≤ log (n:ℝ)) := ⟨_, rfl⟩
    rw [← hH]
    have hmaps : ∀ n ∈ H, Nat.log 2 ⌊log (n:ℝ)⌋₊ ∈ H.image (fun n : ℕ => Nat.log 2 ⌊log (n:ℝ)⌋₊) :=
      fun n hn => Finset.mem_image_of_mem _ hn
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ i : ℕ, ∀ n ∈ H.filter (fun n : ℕ => Nat.log 2 ⌊log (n:ℝ)⌋₊ = i),
        n ∈ A ∧ (2:ℝ) ^ i ≤ log (n:ℝ) ∧ log (n:ℝ) ≤ (2:ℝ) ^ (i + 1) := by
      intro i n hn
      rw [Finset.mem_filter, hH, Finset.mem_filter] at hn
      obtain ⟨⟨hnA, h1⟩, hi⟩ := hn
      have hm1 : 1 ≤ ⌊log (n:ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      have hpow1 : 2 ^ i ≤ ⌊log (n:ℝ)⌋₊ := by
        rw [← hi]; exact Nat.pow_log_le_self 2 (by omega)
      have hpow2 : ⌊log (n:ℝ)⌋₊ < 2 ^ (i + 1) := by
        rw [← hi]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have hfl : (⌊log (n:ℝ)⌋₊ : ℝ) ≤ log (n:ℝ) := Nat.floor_le (by linarith)
      have hfl2 : log (n:ℝ) < ⌊log (n:ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
      refine ⟨hnA, ?_, ?_⟩
      · have : ((2 ^ i : ℕ) : ℝ) ≤ (⌊log (n:ℝ)⌋₊ : ℝ) := by exact_mod_cast hpow1
        push_cast at this
        linarith
      · have : (⌊log (n:ℝ)⌋₊ : ℝ) + 1 ≤ ((2 ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast hpow2
        push_cast at this
        linarith
    calc ∑ i ∈ H.image (fun n : ℕ => Nat.log 2 ⌊log (n:ℝ)⌋₊),
          ∑ n ∈ H.filter (fun n : ℕ => Nat.log 2 ⌊log (n:ℝ)⌋₊ = i), log (n:ℝ) ^ (d / 2) / n
        ≤ ∑ i ∈ H.image (fun n : ℕ => Nat.log 2 ⌊log (n:ℝ)⌋₊), B * 2 ^ (d / 2) * r ^ i := by
          apply Finset.sum_le_sum
          intro i _
          have hpi : (0:ℝ) < (2:ℝ) ^ i := by positivity
          calc ∑ n ∈ H.filter (fun n : ℕ => Nat.log 2 ⌊log (n:ℝ)⌋₊ = i), log (n:ℝ) ^ (d / 2) / n
              ≤ ∑ n ∈ H.filter (fun n : ℕ => Nat.log 2 ⌊log (n:ℝ)⌋₊ = i),
                  ((2:ℝ) ^ (i + 1)) ^ (d / 2) * (n:ℝ)⁻¹ := by
                apply Finset.sum_le_sum
                intro n hn
                obtain ⟨_, h1, h2⟩ := hfib i n hn
                rw [div_eq_mul_inv]
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact Real.rpow_le_rpow (by linarith) h2 (by linarith)
            _ = ((2:ℝ) ^ (i + 1)) ^ (d / 2) *
                  ∑ n ∈ H.filter (fun n : ℕ => Nat.log 2 ⌊log (n:ℝ)⌋₊ = i), (n:ℝ)⁻¹ := by
                rw [Finset.mul_sum]
            _ ≤ ((2:ℝ) ^ (i + 1)) ^ (d / 2) *
                  ∑ n ∈ A.filter (fun n : ℕ => (2:ℝ) ^ i ≤ log (n:ℝ)), (n:ℝ)⁻¹ := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro n hn
                  obtain ⟨hnA, h1, _⟩ := hfib i n hn
                  exact Finset.mem_filter.mpr ⟨hnA, h1⟩
                · intro n _ _; positivity
            _ ≤ ((2:ℝ) ^ (i + 1)) ^ (d / 2) * (B / ((2:ℝ) ^ i) ^ d) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact htail _ (one_le_pow₀ (by norm_num))
            _ = B * 2 ^ (d / 2) * r ^ i := by
                rw [A9E142Tail.pow_identity d i, hr]
                have hne : ((2:ℝ) ^ i) ^ d ≠ 0 := by positivity
                field_simp
                try ring
      _ = B * 2 ^ (d / 2) * ∑ i ∈ H.image (fun n : ℕ => Nat.log 2 ⌊log (n:ℝ)⌋₊), r ^ i := by
          rw [Finset.mul_sum]
      _ ≤ B * 2 ^ (d / 2) * ∑' i : ℕ, r ^ i := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hsum.sum_le_tsum _ (fun i _ => pow_nonneg hr0 i)
      _ = B * 2 ^ (d / 2) * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]
  linarith
