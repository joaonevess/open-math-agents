import OMAStatements.S_mo_299771
namespace ZetaAux
def MA : Matrix (Fin 4) (Fin 4) ℕ := !![1,1,1,1; 0,0,1,1; 0,1,0,1; 1,0,0,1]
def MB : Matrix (Fin 4) (Fin 4) ℕ := !![1,1,1,1; 0,0,1,1; 0,1,0,1; 0,1,1,0]
lemma hA : ∀ i j : Fin 4, MA i j ≤ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [MA]
lemma hB : ∀ i j : Fin 4, MB i j ≤ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [MB]
lemma hAB : MA * MA.transpose = MB * MB.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MA, MB, Matrix.mul_apply, Fin.sum_univ_four]
lemma hno : ∀ j : Fin 4, ¬ (∀ i : Fin 4, MB i 0 = MA i j) := by decide
end ZetaAux


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299771.main) := by
  intro h
  obtain ⟨σ, hσ⟩ := h 4 4 ZetaAux.MA ZetaAux.MB ZetaAux.hA ZetaAux.hB ZetaAux.hAB
  exact ZetaAux.hno (σ 0) (fun i => hσ i 0)
