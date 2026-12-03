import OMAStatements.S_mo_511647

open OMA.S_mo_511647 in
theorem OMA.solution : type_of% @OMA.S_mo_511647.main := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
