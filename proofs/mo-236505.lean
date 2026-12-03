import OMAStatements.S_mo_236505

open OMA.S_mo_236505

namespace ZetaAux236505

noncomputable def P : JointHistogram where
  density := ![![0, 1/4, 0, 0], ![0, 0, 0, 1/4], ![1/4, 0, 0, 0], ![0, 0, 1/4, 0]]
  nonnegative := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  x_uniform := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four]
  y_uniform := by
    intro j
    fin_cases j <;> simp [Fin.sum_univ_four]

noncomputable def Q : JointHistogram where
  density := fun i j => 1/32 + (if i = j then 1/8 else 0)
  nonnegative := by
    intro i j
    split_ifs <;> norm_num
  x_uniform := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  y_uniform := by
    intro j
    fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num

theorem corrP : correlation P = 0 := by
  simp [correlation, P, Fin.sum_univ_four]
  norm_num

theorem corrQ : correlation Q = 15 / 32 := by
  simp [correlation, Q, Fin.sum_univ_four]
  norm_num

theorem miP : mutualInformation P = 2 * Real.log 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  simp [mutualInformation, P, Fin.sum_univ_four]
  norm_num
  rw [h4]; ring

theorem miQ : mutualInformation Q < 2 * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hh : Real.log (1/2 : ℝ) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  have h52 : Real.log (5/2 : ℝ) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have : mutualInformation Q = -(3/8) * Real.log 2 + (5/8) * Real.log (5/2) := by
    simp [mutualInformation, Q, Fin.sum_univ_four]
    norm_num
    rw [hh]
    ring
  rw [this]
  nlinarith

end ZetaAux236505

theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  refine ⟨ZetaAux236505.P, ZetaAux236505.Q, ?_, ?_, ?_⟩
  · rw [ZetaAux236505.corrP]
  · rw [ZetaAux236505.corrP, ZetaAux236505.corrQ]; norm_num
  · rw [ZetaAux236505.miP]; exact ZetaAux236505.miQ
