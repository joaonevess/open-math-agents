import OMAStatements.S_mo_370196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370196.main := by
  intro R _ p _ _
  change @Module.Flat R R _ _ (frobenius R p).toModule ↔ _
  rw [@Module.Flat.iff_forall_isTrivialRelation R R _ _ (frobenius R p).toModule]
  constructor
  · intro h n a x hx
    obtain ⟨k, b, y, h1, h2⟩ := @h n a x hx
    exact ⟨k, b, y, h1, h2⟩
  · intro h l f x hx
    obtain ⟨k, b, y, h1, h2⟩ := h l f x hx
    exact ⟨k, b, y, h1, h2⟩
