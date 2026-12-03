import OMAStatements.S_mo_472437

namespace ZetaAux472437

noncomputable def pp : Fin 2 → Fin 2 → ℝ := fun i j =>
  if i = j then 1 / 2 else if i < j then 1 / 4 else 3 / 4

lemma sig1 : Real.sigmoid (-Real.log 3) = 1 / 4 := by
  rw [Real.sigmoid_def]
  simp [Real.exp_log]
  norm_num

lemma sig2 : Real.sigmoid (Real.log 3) = 3 / 4 := by
  rw [Real.sigmoid_def]
  simp [Real.exp_neg, Real.exp_log]
  norm_num

end ZetaAux472437

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472437.main) := by
  intro h
  have hp : OMA.S_mo_472437.IsPreference (inferInstance : PartialOrder (Fin 2)) ZetaAux472437.pp := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [ZetaAux472437.pp] <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [ZetaAux472437.pp] <;> norm_num
    · intro i
      simp [ZetaAux472437.pp]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [ZetaAux472437.pp] <;> norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [ZetaAux472437.pp] <;> norm_num
  obtain ⟨c, hc, hall⟩ := h 2 inferInstance ZetaAux472437.pp hp
  have := hall ![-Real.log 3, 0]
  simp only [OMA.S_mo_472437.loss, Fin.sum_univ_two] at this
  simp [ZetaAux472437.pp, ZetaAux472437.sig1, ZetaAux472437.sig2] at this
  linarith
