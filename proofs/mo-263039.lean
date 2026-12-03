import OMAStatements.S_mo_263039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263039.main := by
  intro R M _ _ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  constructor
  · intro h n r T hT
    have h' := @h n r T (by
      ext x
      simpa using hT x)
    obtain ⟨k, a, U, h1, h2⟩ := h'
    refine ⟨k, a, U, h2, fun i x => ?_⟩
    rw [h1 i]
    simp
  · intro h l f x hx
    obtain ⟨k, a, U, h1, h2⟩ := h l f x (fun y => by simpa using LinearMap.congr_fun hx y)
    refine ⟨k, a, U, fun i => ?_, h1⟩
    ext y
    simp [h2 i y]
