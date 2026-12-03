import OMAStatements.S_mo_294677

namespace ZetaAux294677

open OMA.S_mo_294677

noncomputable def tv (t : ℝ) : SL3 :=
  ⟨Matrix.transvection (0 : Fin 3) 1 t, Matrix.det_transvection_of_ne (0 : Fin 3) 1 (by decide) t⟩

noncomputable def dg (a : ℝ) (ha : a ≠ 0) : SL3 :=
  ⟨Matrix.diagonal ![a, 1, a⁻¹], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp [ha]⟩

lemma tv_zero : tv 0 = 1 := by
  apply Subtype.ext
  simp [tv, Matrix.transvection]

lemma tv_cont : Continuous tv := by
  unfold tv
  apply Continuous.subtype_mk
  refine continuous_matrix (fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply] <;> fun_prop

lemma tv_ne : tv 1 ≠ 1 := by
  intro h
  have := congrArg (fun g : SL3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h
  simp [tv, Matrix.transvection] at this

lemma conj_eq (a : ℝ) (ha : a ≠ 0) : tv a * dg a ha = dg a ha * tv 1 := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tv, dg, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
      Matrix.single_apply, ha]

end ZetaAux294677

theorem OMA.solution : type_of% @OMA.S_mo_294677.main := by
  intro d hcont hnn hsep hinv
  have hc : 0 < d (ZetaAux294677.tv 1) 1 :=
    lt_of_le_of_ne (hnn _ _) (fun h => ZetaAux294677.tv_ne ((hsep _ _).1 h.symm))
  refine ⟨d (ZetaAux294677.tv 1) 1, hc, fun ε hε => ?_⟩
  have hct : Continuous (fun t => d (ZetaAux294677.tv t) 1) :=
    hcont.comp ZetaAux294677.tv_cont
  have h0 : d (ZetaAux294677.tv 0) 1 = 0 := by
    rw [ZetaAux294677.tv_zero]
    exact (hsep _ _).2 rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hct.continuousAt ε hε
  have hδ2 : δ / 2 ≠ 0 := by positivity
  refine ⟨ZetaAux294677.tv (δ / 2), ZetaAux294677.dg (δ / 2) hδ2, ?_, ?_⟩
  · have := hball (x := δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith)
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (hnn _ _)] at this
    exact this
  · rw [ZetaAux294677.conj_eq (δ / 2) hδ2]
    rw [← hinv _ _ (ZetaAux294677.dg (δ / 2) hδ2)⁻¹, inv_mul_cancel_left, inv_mul_cancel]
