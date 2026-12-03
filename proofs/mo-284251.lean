import OMAStatements.S_mo_284251

namespace ZetaAux
open OMA.S_mo_284251

theorem sol : (A.submatrix Fin.succ Fin.castSucc).rank = 4 := by
  set M := A.submatrix Fin.succ Fin.castSucc with hM
  have hker : LinearMap.ker M.mulVecLin = Submodule.span ℚ {(![-1, 1, -1, -1, 1] : Fin 5 → ℚ)} := by
    ext x
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
    constructor
    · intro hx
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      have h2 := congrFun hx 2
      have h3 := congrFun hx 3
      have h4 := congrFun hx 4
      simp [hM, A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.submatrix] at h0 h1 h2 h3 h4
      refine ⟨x 1, ?_⟩
      funext i
      fin_cases i <;> simp <;> linarith
    · rintro ⟨c, rfl⟩
      funext i
      fin_cases i <;> simp [hM, A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.submatrix] <;> ring
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, finrank_span_singleton (by simp)] at hrn
  simp at hrn
  unfold Matrix.rank
  omega

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_284251.main := ZetaAux.sol
