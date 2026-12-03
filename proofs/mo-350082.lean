import OMAStatements.S_mo_350082

namespace ZetaAux
open OMA.S_mo_350082

theorem mem_candidates {n : ℕ} : ∀ l : List (Fin n), l ∈ candidates n l.length := by
  intro l
  induction l with
  | nil => simp [candidates]
  | cons a l ih =>
    simp only [List.length_cons, candidates, List.mem_flatMap, List.mem_map]
    exact ⟨l, ih, a, List.mem_finRange a, rfl⟩
end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by
  intro W _ _ n G _ w s target tours l
  constructor
  · intro h
    simp only [tours, List.mem_filter, decide_eq_true_eq] at h
    exact h.2
  · intro h
    simp only [tours, List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, h⟩
    rw [List.mem_flatMap]
    refine ⟨l.length, ?_, ZetaAux.mem_candidates l⟩
    have := h.2.1.length_le_card
    simp only [List.length_cons, Fintype.card_fin] at this
    exact List.mem_range.2 (by omega)
