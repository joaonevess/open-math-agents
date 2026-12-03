import OMAStatements.S_mo_169152

open CategoryTheory
open CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_169152.main := by
  intro C _ A B Cobj X P f g xA xB pA pB hX hP σ χ h1 h2 h3 h4
  refine ⟨⟨σ, χ, ?_, ?_⟩, rfl, rfl⟩
  · apply hX.hom_ext
    · simp [h1, h3]
    · simp [h2, h4]
  · apply hP.hom_ext
    · simp [h1, h3]
    · simp [h2, h4]
