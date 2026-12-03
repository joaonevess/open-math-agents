import OMAStatements.S_arxiv_1912_08734

namespace ZetaAux
open OMA.S_arxiv_1912_08734

theorem norm_eq (τ ω : ℝ) :
    ‖Complex.exp (-(Complex.I * (τ : ℂ) * (ω : ℂ))) - 1‖ = 2 * |Real.sin (τ * ω / 2)| := by
  have h : -(Complex.I * (τ : ℂ) * (ω : ℂ)) = Complex.I * ((-(τ * ω) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  congr 1
  rw [show -(τ * ω) / 2 = -(τ * ω / 2) by ring, Real.sin_neg, abs_neg]

theorem bdd (τb ω : ℝ) :
    BddAbove ((fun τ : ℝ => ‖Complex.exp (-(Complex.I * (τ : ℂ) * (ω : ℂ))) - 1‖) '' Set.Icc 0 τb) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨τ, _, rfl⟩
  simp only [norm_eq]
  linarith [Real.abs_sin_le_one (τ * ω / 2)]

theorem abs_sin_mono (y y' : ℝ) (h : |y| ≤ |y'|) (h' : |y'| ≤ Real.pi / 2) :
    |Real.sin y| ≤ |Real.sin y'| := by
  have hc1 : Real.cos |y'| ≤ Real.cos |y| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h
  have hc2 : 0 ≤ Real.cos |y'| :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg y', Real.pi_pos], h'⟩
  rw [Real.cos_abs, Real.cos_abs] at hc1
  rw [Real.cos_abs] at hc2
  rw [← sq_le_sq, Real.sin_sq, Real.sin_sq]
  have := pow_le_pow_left₀ hc2 hc1 2
  linarith

end ZetaAux

open OMA.S_arxiv_1912_08734 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08734.main := by
  intro ω τb hτb
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold phi
    apply IsGreatest.csSup_eq
    refine ⟨⟨τb, ⟨hτb, le_rfl⟩, ZetaAux.norm_eq τb ω⟩, ?_⟩
    rintro _ ⟨τ, ⟨h0, h1⟩, rfl⟩
    simp only [ZetaAux.norm_eq]
    have hy : |τ * ω / 2| ≤ |τb * ω / 2| := by
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hτb]
      have := abs_nonneg ω
      nlinarith
    have hy' : |τb * ω / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hτb]
      rw [abs_mul, abs_of_nonneg hτb, mul_comm] at h
      show _ / |(2:ℝ)| ≤ _
      rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    have := ZetaAux.abs_sin_mono _ _ hy hy'
    linarith
  · intro h
    have hω : ω ≠ 0 := by
      rintro rfl
      simp at h
      linarith [Real.pi_pos]
    have hωpos : 0 < |ω| := abs_pos.mpr hω
    unfold phi
    apply IsGreatest.csSup_eq
    refine ⟨⟨Real.pi / |ω|, ⟨by positivity, ?_⟩, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hωpos]
      rw [abs_mul, abs_of_nonneg hτb] at h
      linarith
    · simp only [ZetaAux.norm_eq]
      rcases lt_or_gt_of_ne hω with hn | hp
      · rw [abs_of_neg hn]
        have : Real.pi / -ω * ω / 2 = -(Real.pi / 2) := by
          field_simp
        rw [this, Real.sin_neg, Real.sin_pi_div_two]
        norm_num
      · rw [abs_of_pos hp]
        have : Real.pi / ω * ω / 2 = Real.pi / 2 := by
          field_simp
        rw [this, Real.sin_pi_div_two]
        norm_num
    · rintro _ ⟨τ, _, rfl⟩
      simp only [ZetaAux.norm_eq]
      linarith [Real.abs_sin_le_one (τ * ω / 2)]
  · intro τ₁ h0 h1
    unfold phi
    refine csSup_le_csSup (ZetaAux.bdd τb ω) ⟨_, 0, ⟨le_rfl, h0⟩, rfl⟩ ?_
    exact Set.image_mono (Set.Icc_subset_Icc_right h1)
