import OMAStatements.S_mo_262250

namespace ZE

theorem r1 : (4:ℝ) ^ ((1:ℝ) / 2) = 2 := by
  rw [← Real.sqrt_eq_rpow]
  rw [show (4:ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem r2 : (4:ℝ) ^ ((1:ℝ) + 1 / 2) = 8 := by
  rw [Real.rpow_add (by norm_num), Real.rpow_one, r1]; norm_num

theorem r3 : (4:ℝ) ^ ((1:ℝ) / 2 + 1 - 1) = 2 := by
  have : (1:ℝ) / 2 + 1 - 1 = 1 / 2 := by ring
  rw [this]; exact r1

end ZE

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262250.main) := by
  intro h
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have key := h 2 4 ![4, 5] (1 / 2) 1 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by
      intro i
      fin_cases i <;> simp)
    (by
      intro d hd hle i
      have e : ((4 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = 2 := by rw [h4]; exact ZE.r1
      have hb : ∀ j, |d j| ≤ 2 := by
        intro j
        have := hle j
        rw [e] at this
        exact_mod_cast this
      have h0 := hb 0
      have h1 := hb 1
      simp [Fin.sum_univ_two] at hd
      rw [abs_le] at h0 h1
      fin_cases i <;> simp <;> omega)
    (by norm_num)
    (by
      have e : ((4 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) + 1 / 2) = 8 := by
        rw [h4]; simpa using ZE.r2
      rw [e]; norm_num)
    (by
      have e : ((4 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) + 1 / 2) = 8 := by
        rw [h4]; simpa using ZE.r2
      rw [e]; norm_num)
  obtain ⟨m, hm1, hm2, hm3⟩ := key
  have e : ((4 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ((1 : ℕ) : ℝ) - 1) = 2 := by
    rw [h4]; simpa using ZE.r3
  rw [e] at hm1 hm2
  have hm1' : 2 < m := by exact_mod_cast hm1
  have hm2' : m < 11 := by
    have : (m : ℝ) < 11 := by norm_num at hm2 ⊢; linarith
    exact_mod_cast this
  have h0 := hm3 0
  have h1 := hm3 1
  simp at h0 h1
  interval_cases m <;> omega

