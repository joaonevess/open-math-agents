import OMAReductions.R_oeis_a261176_R1

namespace A7A261176

open OMA.S_oeis_a261176

def f1 : Fin 1 × Fin 1 → ℕ := fun _ => 1

def f2 : Fin 2 × Fin 2 → ℕ := fun p => [3, 1, 2, 4].getD (p.1.val * 2 + p.2.val) 0

def f3 : Fin 3 × Fin 3 → ℕ := fun p =>
  [8, 2, 7, 4, 6, 9, 1, 3, 5].getD (p.1.val * 3 + p.2.val) 0

def f4 : Fin 4 × Fin 4 → ℕ := fun p =>
  [5, 15, 3, 11, 10, 6, 9, 13, 4, 12, 2, 1, 8, 16, 14, 7].getD (p.1.val * 4 + p.2.val) 0

def f5 : Fin 5 × Fin 5 → ℕ := fun p =>
  [1, 17, 19, 13, 11, 7, 14, 8, 16, 22, 21, 6, 24, 4, 2, 3, 18, 12, 20, 10, 23, 9, 15, 25,
    5].getD (p.1.val * 5 + p.2.val) 0

def f6 : Fin 6 × Fin 6 → ℕ := fun p =>
  [13, 4, 16, 34, 17, 31, 26, 8, 32, 28, 14, 7, 2, 12, 24, 20, 21, 35, 22, 6, 36, 30, 10, 5, 11,
    33, 18, 9, 15, 25, 23, 19, 27, 3, 29, 1].getD (p.1.val * 6 + p.2.val) 0

end A7A261176

open A7A261176 in
theorem OMA.solution : OMA.R_oeis_a261176_R1.H1 := by
  intro n h1 h6
  interval_cases n
  · exact ⟨f1, by decide, by decide, by decide⟩
  · exact ⟨f2, by decide, by decide, by decide⟩
  · exact ⟨f3, by decide, by decide, by decide⟩
  · exact ⟨f4, by decide, by decide, by decide⟩
  · exact ⟨f5, by decide, by decide, by decide⟩
  · exact ⟨f6, by decide, by decide, by decide⟩
