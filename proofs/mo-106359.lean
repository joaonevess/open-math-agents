import OMAStatements.S_mo_106359

theorem OMA.solution : type_of% @OMA.S_mo_106359.main := by
  refine ⟨fun r => if r = 7 then -1 else -3, fun r => if r = 19 then -1 else 1,
    fun r => if r = 7 then 1 else if r = 19 then 3 else 0,
    fun r => if r = 7 then -1 else if r = 11 then 2 else if r = 19 then 1 else 0, ?_⟩
  intro p hp h4 h3 hlt
  interval_cases p
  all_goals first
    | (exfalso; omega)
    | (exfalso; norm_num at hp; done)
    | decide +kernel
