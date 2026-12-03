import OMAStatements.S_mo_43555

theorem OMA.solution : type_of% @OMA.S_mo_43555.main := by
  intro n p history actual maxSize pastCost T B hT hB hp hsum hex
  classical
  obtain ⟨b0, hb0⟩ := hex
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun b => OMA.S_mo_43555.feasible actual b maxSize pastCost T B)
    (OMA.S_mo_43555.relativeEntropyAfter p history)
    ⟨b0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb0⟩⟩
  exact ⟨b, (Finset.mem_filter.1 hb).2,
    fun b' hb' => hmax b' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'⟩)⟩
