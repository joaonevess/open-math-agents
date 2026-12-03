import OMAStatements.S_mo_287223

theorem OMA.solution : type_of% @OMA.S_mo_287223.main := by
  intro D r tau u0
  exact ⟨fun n => Nat.rec u0 (fun _ v => OMA.S_mo_287223.step D r tau v) n, rfl, fun n => rfl⟩
