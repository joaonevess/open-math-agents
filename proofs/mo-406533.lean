import OMAStatements.S_mo_406533

namespace ZetaAux406533

lemma det_sub_single {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (a : ι)
    (s : ℝ) :
    (P - Matrix.single a a s).det = P.det - s * P.adjugate a a := by
  have h : P - Matrix.single a a s = P.updateRow a (P a + (-s) • Pi.single a 1) := by
    ext i j
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = i
      · subst hj
        simp [Matrix.updateRow_apply, Matrix.single_apply]
        ring
      · simp [Matrix.updateRow_apply, Matrix.single_apply, hj]
        intro h
        exact absurd h.symm hj
    · simp [Matrix.updateRow_apply, Matrix.single_apply, hi]
      intro h
      exact absurd h.symm hi
  rw [h, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    Matrix.adjugate_apply]
  ring

end ZetaAux406533

theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ hN a s z L P D
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have h : algebraMap ℝ (Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) z - (L + D) =
      P - D := by
    show _ = z • 1 - L - D
    rw [Algebra.algebraMap_eq_smul_one]
    abel
  rw [h]
  show (P - Matrix.single a a s).det = 0 ↔ _
  rw [ZetaAux406533.det_sub_single]
