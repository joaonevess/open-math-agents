import OMAStatements.S_mo_162370

theorem OMA.solution : type_of% @OMA.S_mo_162370.main := by
  intro n k _ hk f
  constructor
  · rintro ⟨hc, hf⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hinv1 : ∀ x, f^[j] (f x) = x := fun x => by
      rw [← Function.iterate_succ_apply f j x]; exact congrFun hf x
    have hinv2 : ∀ x, f (f^[j] x) = x := fun x => by
      rw [← Function.iterate_succ_apply' f j x]; exact congrFun hf x
    refine ⟨⟨⟨f, f^[j], hinv1, hinv2⟩, hc, hc.iterate j⟩, rfl, hf⟩
  · rintro ⟨h, rfl, hh⟩
    exact ⟨h.continuous, hh⟩
