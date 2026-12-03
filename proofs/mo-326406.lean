import OMAStatements.S_mo_326406

theorem OMA.solution : type_of% @OMA.S_mo_326406.main := by
  refine ⟨DihedralGroup 4 × Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance, ?_⟩
  refine ⟨{(DihedralGroup.r 0, 1), (DihedralGroup.r 0, Multiplicative.ofAdd 1),
      (DihedralGroup.r 1, 1), (DihedralGroup.r 3, 1), (DihedralGroup.sr 0, 1),
      (DihedralGroup.sr 2, Multiplicative.ofAdd 1)}, 2, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨(DihedralGroup.r 1, 1), (DihedralGroup.sr 0, 1), by decide +kernel⟩
