import OMAStatements.S_mo_172331

open OMA.S_mo_172331 in
theorem OMA.solution : type_of% @OMA.S_mo_172331.main := by
  intro D M A R xs
  simp only [diamond, Sat]
  intro h
  exact h ⟨fun _ _ => True⟩ trivial
