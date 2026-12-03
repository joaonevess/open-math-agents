import OMAStatements.S_oeis_a259934

open OMA.S_oeis_a259934

theorem OMA.solution : type_of% @OMA.S_oeis_a259934.main := by
  intro a _ h k hk
  have h1 := h (k + 1) (by omega)
  have h2 := h (k + 2) (by omega)
  simp only [Nat.add_sub_cancel] at h1
  have h2' : a (k + 2) = a (k + 1) + d (a (k + 2)) := by simpa using h2
  have e : d (a (k + 2)) = d (a (k + 1)) := by omega
  have e2 : a (k + 2) = a (k + 1) + d (a (k + 1)) := by omega
  rw [← e2, e]
