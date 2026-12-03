import OMAStatements.S_mo_267905

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [Finset.mem_sub]
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨a+a, Finset.add_mem_add ha ha, a+a, Finset.add_mem_add ha ha, by ring⟩
  · exact ⟨a+a, Finset.add_mem_add ha ha, b+a, Finset.add_mem_add hb ha, by ring⟩
  · exact ⟨c+a, Finset.add_mem_add hc ha, d+a, Finset.add_mem_add hd ha, by ring⟩
  · exact ⟨a+c, Finset.add_mem_add ha hc, b+d, Finset.add_mem_add hb hd, by ring⟩
