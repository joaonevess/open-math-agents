import OMAStatements.S_mo_355607

theorem ZetaAux.root (y : ℝ) : ∃ x : ℝ, 1 + x ^ 3 - x * y = 0 := by
  have hy : y ≤ |y| := le_abs_self y
  have hu : 0 ≤ |y| := abs_nonneg y
  have hcont : ContinuousOn (fun x : ℝ => 1 + x ^ 3 - x * y) (Set.Icc (-(|y| + 2)) 0) := by
    fun_prop
  have hle : -(|y| + 2) ≤ 0 := by linarith
  have h1 : (fun x : ℝ => 1 + x ^ 3 - x * y) (-(|y| + 2)) ≤ 0 := by
    show 1 + (-(|y| + 2)) ^ 3 - (-(|y| + 2)) * y ≤ 0
    nlinarith [mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu, mul_nonneg (add_nonneg hu (by norm_num : (0:ℝ) ≤ 2)) (sub_nonneg.2 hy)]
  have h2 : 0 ≤ (fun x : ℝ => 1 + x ^ 3 - x * y) 0 := by norm_num
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hcont ⟨h1, h2⟩
  exact ⟨x, hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_355607.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f r s ⟨⟨x0, hx0⟩, hx1⟩ ⟨⟨y0, hy0⟩, hy1⟩
    constructor
    · intro hrs
      subst hrs
      exact ⟨⟨y0, hy0⟩, hy1⟩
    · rintro ⟨⟨y1, h1⟩, h2⟩
      apply le_antisymm
      · obtain ⟨x, hx⟩ := h2 y0
        exact hx.trans (hy0 x)
      · obtain ⟨x, hx⟩ := hy1 y1
        exact hx.trans (h1 x)
  · intro X Y f e r he ⟨⟨x0, hx0⟩, hx1⟩
    refine ⟨⟨e x0, fun x => ?_⟩, fun y => ?_⟩
    · show f x (e x0) ≤ r
      rw [he x (e x0), e.symm_apply_apply]; exact hx0 (e x)
    · obtain ⟨y', hy'⟩ := hx1 (e.symm y)
      refine ⟨e.symm y', ?_⟩
      show r ≤ f (e.symm y') y
      rw [he (e.symm y') y, e.apply_symm_apply]; exact hy'
  · refine ⟨fun q => 1 - 2 * (1 + q.1 ^ 3 - q.1 * q.2) ^ 2, ?_,
      ⟨⟨0, fun y => ?_⟩, fun x => ?_⟩, ⟨⟨0, fun x => ?_⟩, fun y => ?_⟩⟩
    · fun_prop
    · norm_num
    · by_cases hx : x = 0
      · exact ⟨0, by subst hx; norm_num⟩
      · refine ⟨(1 + x ^ 3) / x, ?_⟩
        have : 1 + x ^ 3 - x * ((1 + x ^ 3) / x) = 0 := by field_simp; ring
        show -1 ≤ 1 - 2 * (1 + x ^ 3 - x * ((1 + x ^ 3) / x)) ^ 2
        rw [this]; norm_num
    · show 1 - 2 * (1 + x ^ 3 - x * 0) ^ 2 ≤ 1
      nlinarith [sq_nonneg (1 + x ^ 3 - x * 0)]
    · obtain ⟨x, hx⟩ := ZetaAux.root y
      refine ⟨x, ?_⟩
      show 1 ≤ 1 - 2 * (1 + x ^ 3 - x * y) ^ 2
      rw [hx]; norm_num
