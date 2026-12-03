import OMAStatements.S_mo_182256

namespace ZMS
open OMA.S_mo_182256 Matrix Set

theorem vecMul_row {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    B.vecMulLinear (A.row i) = (A * B).row i := by
  funext j
  simp [Matrix.row, Matrix.vecMul, dotProduct, Matrix.mul_apply]

theorem part1 {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    rowSimplex (M * N) = N.vecMulLinear '' rowSimplex M := by
  unfold rowSimplex
  rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero]
  congr 2
  rw [← Set.range_comp]
  ext y
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (vecMul_row M N i)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (vecMul_row M N i).symm⟩

end ZMS

theorem OMA.solution : type_of% @OMA.S_mo_182256.main := by
  intro d M N
  refine ⟨ZMS.part1 M N, ?_, ?_⟩
  · intro u v
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_transpose]
    rw [dotProduct_comm u, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  · intro hdet
    have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
    refine ⟨?_, ?_⟩
    · rw [← ZMS.part1 M M⁻¹, Matrix.mul_nonsing_inv M hu]
    · intro i
      rw [ZMS.vecMul_row, Matrix.nonsing_inv_mul M hu]
