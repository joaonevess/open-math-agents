import OMAStatements.S_mo_361420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361420.main := by
  intro n U _ V K hV ε hε p hp f g hf hg hf0 hg0
  have := ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => U) (K := K)
    (a := -ε) (b := ε) (t₀ := 0) (f := f) (g := g)
    (fun _ _ => hV) (by constructor <;> linarith)
    (fun t ht => ⟨(hf t ht).2, (hf t ht).1⟩)
    (fun t ht => ⟨(hg t ht).2, (hg t ht).1⟩)
    (by rw [hf0, hg0])
  exact this
