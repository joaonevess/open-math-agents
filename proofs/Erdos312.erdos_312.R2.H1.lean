import OMAReductions.R_Erdos312_erdos_312_R2

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R2.H1 := by
  rintro ⟨c, hc, h⟩
  have hcR : (0:ℝ) < c := by exact_mod_cast hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / (2 * c), by positivity, ?_⟩
  intro K hK
  have hK'1 : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hK'le : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le (by linarith)
  have hK'lt : K < (⌊K⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one K
  have hK'R : (1:ℝ) ≤ (⌊K⌋₊ : ℝ) := by exact_mod_cast hK'1
  obtain ⟨N₀, hN₀⟩ := h ⌊K⌋₊ hK'1
  refine ⟨N₀, fun n a hna => ?_⟩
  obtain ⟨hn, hsum⟩ := hna
  have hsumQ : ((⌊K⌋₊ : ℕ) : ℚ) < ∑ i : Fin n, (a i : ℚ)⁻¹ := by
    have : (((⌊K⌋₊ : ℕ) : ℚ) : ℝ) < ((∑ i : Fin n, (a i : ℚ)⁻¹ : ℚ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  obtain ⟨S, hS1, hS2⟩ := hN₀ n a hn hsumQ
  have hS2R : ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1 := by
    have : ((∑ i ∈ S, (a i : ℚ)⁻¹ : ℚ) : ℝ) ≤ ((1:ℚ):ℝ) := by exact_mod_cast hS2
    push_cast at this
    exact this
  refine ⟨S, ?_, hS2R⟩
  have hS1R : (2:ℝ) ^ ⌊K⌋₊ * (1 - ∑ i ∈ S, (a i : ℝ)⁻¹) ^ c < 1 := by
    have : ((2 ^ ⌊K⌋₊ * (1 - ∑ i ∈ S, (a i : ℚ)⁻¹) ^ c : ℚ) : ℝ) < ((1:ℚ):ℝ) := by
      exact_mod_cast hS1
    push_cast at this
    exact this
  set t := 1 - ∑ i ∈ S, (a i : ℝ)⁻¹ with ht
  have ht0 : 0 ≤ t := by linarith
  suffices hsuff : t < Real.exp (-(Real.log 2 / (2 * c) * K)) by linarith
  by_contra hcon
  push_neg at hcon
  have e1 : Real.exp (-(Real.log 2 / (2 * c) * K)) ^ c ≤ t ^ c :=
    pow_le_pow_left₀ (Real.exp_pos _).le hcon c
  have e2 : Real.exp (-(Real.log 2 / (2 * c) * K)) ^ c = Real.exp (-(Real.log 2 * K / 2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have e3 : Real.exp (-((⌊K⌋₊ : ℝ) * Real.log 2)) ≤ Real.exp (-(Real.log 2 * K / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have e4 : (2:ℝ) ^ ⌊K⌋₊ * Real.exp (-((⌊K⌋₊ : ℝ) * Real.log 2)) = 1 := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact mul_inv_cancel₀ (by positivity)
  have e5 : (1:ℝ) ≤ 2 ^ ⌊K⌋₊ * t ^ c := by
    calc (1:ℝ) = 2 ^ ⌊K⌋₊ * Real.exp (-((⌊K⌋₊ : ℝ) * Real.log 2)) := e4.symm
      _ ≤ 2 ^ ⌊K⌋₊ * Real.exp (-(Real.log 2 * K / 2)) := by gcongr
      _ = 2 ^ ⌊K⌋₊ * Real.exp (-(Real.log 2 / (2 * c) * K)) ^ c := by rw [e2]
      _ ≤ 2 ^ ⌊K⌋₊ * t ^ c := by gcongr
  linarith
