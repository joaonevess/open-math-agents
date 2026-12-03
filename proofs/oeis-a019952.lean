import OMAStatements.S_oeis_a019952
import Mathlib

namespace ZetaAux019952
open OMA.S_oeis_a019952

theorem notEq : ¬ (type_of% @OMA.S_oeis_a019952.main) := by
  rintro ⟨a, b, -, -, ha1, hb1, -, -, -, -, -, -, -, -, -, hdig, -⟩
  have h := hdig 1 le_rfl
  rw [ha1, hb1] at h
  have h2 := Nat.mod_lt (⌊(10 : ℝ) ^ (1 - 1) * target⌋₊) (by norm_num : 10 > 0)
  have h3 : digit 1 < 10 := h2
  omega
end ZetaAux019952

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a019952.main) := ZetaAux019952.notEq
