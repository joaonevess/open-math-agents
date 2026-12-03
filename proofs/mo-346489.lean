import OMAStatements.S_mo_346489

open Polynomial

namespace ZetaAux

def gTab : Fin 6 → Fin 6 → Bool := ![![false,false,true,true,true,true], ![false,false,false,false,true,true],
  ![true,false,false,true,false,false], ![true,false,true,false,false,false],
  ![true,true,false,false,false,false], ![true,true,false,false,false,false]]

def hTab : Fin 6 → Fin 6 → Bool := ![![false,false,true,false,true,true], ![false,false,true,false,true,true],
  ![true,true,false,true,false,false], ![false,false,true,false,false,false],
  ![true,true,false,false,false,false], ![true,true,false,false,false,false]]

def G : SimpleGraph (Fin 6) where
  Adj a b := gTab a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def H : SimpleGraph (Fin 6) where
  Adj a b := hTab a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (gTab a b = true))
instance : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (hTab a b = true))

theorem lapG : G.lapMatrix ℚ = !![(4:ℚ), 0, -1, -1, -1, -1; 0, 2, 0, 0, -1, -1; -1, 0, 2, -1, 0, 0;
    -1, 0, -1, 2, 0, 0; -1, -1, 0, 0, 2, 0; -1, -1, 0, 0, 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, G, gTab] <;> decide

theorem lapH : H.lapMatrix ℚ = !![(3:ℚ), 0, -1, 0, -1, -1; 0, 3, -1, 0, -1, -1; -1, -1, 3, -1, 0, 0;
    0, 0, -1, 1, 0, 0; -1, -1, 0, 0, 2, 0; -1, -1, 0, 0, 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, H, hTab] <;> decide

set_option maxHeartbeats 4000000 in
theorem cpG : (!![(4:ℚ), 0, -1, -1, -1, -1; 0, 2, 0, 0, -1, -1; -1, 0, 2, -1, 0, 0;
    -1, 0, -1, 2, 0, 0; -1, -1, 0, 0, 2, 0; -1, -1, 0, 0, 0, 2] : Matrix (Fin 6) (Fin 6) ℚ).charpoly
    = X^6 - 14 * X^5 + 73 * X^4 - 176 * X^3 + 192 * X^2 - 72 * X := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp (maxSteps := 4000000) [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.charmatrix_apply, Fin.succAbove, map_ofNat, Polynomial.C_neg, Polynomial.C_1]
  ring

set_option maxHeartbeats 4000000 in
theorem cpH : (!![(3:ℚ), 0, -1, 0, -1, -1; 0, 3, -1, 0, -1, -1; -1, -1, 3, -1, 0, 0;
    0, 0, -1, 1, 0, 0; -1, -1, 0, 0, 2, 0; -1, -1, 0, 0, 0, 2] : Matrix (Fin 6) (Fin 6) ℚ).charpoly
    = X^6 - 14 * X^5 + 73 * X^4 - 176 * X^3 + 192 * X^2 - 72 * X := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp (maxSteps := 4000000) [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.charmatrix_apply, Fin.succAbove, map_ofNat, Polynomial.C_neg, Polynomial.C_1]
  ring

theorem noIso : IsEmpty (G ≃g H) := by
  refine ⟨fun φ => ?_⟩
  have h := φ.degree_eq 0
  have h0 : G.degree 0 = 4 := by decide
  have : ∀ w : Fin 6, H.degree w ≠ 4 := by decide
  exact this _ (h.trans h0)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_346489.main := by
  refine ⟨ZetaAux.G, ZetaAux.H, inferInstance, inferInstance, ?_, ZetaAux.noIso⟩
  rw [ZetaAux.lapG, ZetaAux.lapH, ZetaAux.cpG, ZetaAux.cpH]
