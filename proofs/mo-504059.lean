import OMAStatements.S_mo_504059

namespace ZetaAux
open OMA.S_mo_504059

def cx : LatticeComplex where
  cells := {(0, 1), (0, 0), (1, 1), (2, 2)}
  ordered := by decide
  endpoints := by decide
  commonFace := by decide
  oneDimensional := ⟨(0, 1), by decide, by decide⟩

theorem pts (t : ℤ) (ht : 0 < t) : latticePoints cx t = insert (2 * t) (Finset.Icc 0 t) := by
  ext x
  simp only [latticePoints, cx, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_Icc]
  constructor
  · rintro ⟨c, hc, h⟩
    rcases hc with rfl | rfl | rfl | rfl <;> simp at h <;> omega
  · intro h
    rcases h with h | h
    · exact ⟨(2, 2), by simp, by simp; omega⟩
    · exact ⟨(0, 1), by simp, by simp; omega⟩

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main) := by
  intro h
  have key := h ZetaAux.cx (Polynomial.X + Polynomial.C 2) (by
    intro t ht
    rw [ZetaAux.pts t ht, Finset.card_insert_of_notMem (by simp; omega), Int.card_Icc]
    simp
    omega) 1 one_pos
  simp at key
