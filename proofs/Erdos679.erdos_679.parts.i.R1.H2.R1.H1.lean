import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨K, hK, hN⟩ := h m hm
  refine ⟨K, hK, fun N => ?_⟩
  obtain ⟨n, hn, hk⟩ := hN N
  refine ⟨n, hn, fun k hKk hkn => ?_⟩
  have hb := hk k hKk hkn
  set w := (n - k).primeFactors.card
  set L := Nat.log 2 k
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  -- log k ≤ L + 1
  have hlogL : Real.log k ≤ (L : ℝ) + 1 := by
    have h2 : (k : ℝ) < 2 ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) k
    have hl := Real.log_lt_log (by linarith) h2
    rw [Real.log_pow] at hl
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      linarith
    push_cast at hl
    nlinarith
  have hll : Real.log (Real.log k) ≤ Real.log ((L : ℝ) + 1) := Real.log_le_log hlogk hlogL
  -- take logs of the integer bound
  have hR : (((L + 1) ^ (m * w) : ℕ) : ℝ) < ((k ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hb
  push_cast at hR
  have hlog := Real.log_lt_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have h1 : (w : ℝ) * Real.log (Real.log k) ≤ w * Real.log ((L : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hll hw0
  have h2 : (w : ℝ) * Real.log ((L : ℝ) + 1) < (1 + 1 / (m : ℝ)) * Real.log k := by
    have hmpos : (0 : ℝ) < m := by linarith
    have : (m : ℝ) * ((w : ℝ) * Real.log ((L : ℝ) + 1)) < (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log k) := by
      have e : (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log k) = ((m : ℝ) + 1) * Real.log k := by
        field_simp
      rw [e]; nlinarith
    exact lt_of_mul_lt_mul_left this hmpos.le
  linarith
