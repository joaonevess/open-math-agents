import OMAStatements.S_mo_352230
import Mathlib

open Polynomial
theorem ZetaAux.rm (c : ℝ) :
    ((!![0, c; c, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.rootMultiplicity 0) = if c = 0 then 2 else 0 := by
  have hc : (!![0, c; c, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly = X ^ 2 - C (c ^ 2) := by
    rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
    ring
  rw [hc]
  by_cases h : c = 0
  · subst h
    simp
    have : (X : ℝ[X]) ^ 2 = (X - C 0) ^ 2 := by simp
    rw [this, rootMultiplicity_X_sub_C_pow]
  · rw [if_neg h]
    apply rootMultiplicity_eq_zero
    simp [h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352230.main) := by
  intro h
  let cM : Fin 2 → ℝ := fun a => if a.val = 0 then 1 else -1
  let cN : Fin 8 → ℝ := fun a => if a.val = 0 then 2 else if a.val = 1 then -2 else 0
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun a => !![0, cM a; cM a, 0]
  let N : Fin 8 → Matrix (Fin 2) (Fin 2) ℝ := fun a => !![0, cN a; cN a, 0]
  have hM : OMA.S_mo_352230.hasMoments (k := 0) (id : Fin 2 → Fin (0 + 2)) (fun _ => (1 : ℝ)) M := by
    constructor
    · intro a
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;> simp [M]
      · intro i j hi hj
        fin_cases i <;> fin_cases j <;> simp [M] at hi hj ⊢
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      simp [OMA.S_mo_352230.average, M, cM, Fin.sum_univ_two]
  have hN : OMA.S_mo_352230.hasMoments (k := 0) (id : Fin 2 → Fin (0 + 2)) (fun _ => (1 : ℝ)) N := by
    constructor
    · intro a
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;> simp [N]
      · intro i j hi hj
        fin_cases i <;> fin_cases j <;> simp [N] at hi hj ⊢
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      simp [OMA.S_mo_352230.average, N, cN, Fin.sum_univ_succ]
      norm_num
  have key := h 0 2 2 8 (by norm_num) (by norm_num) id Function.surjective_id (fun _ => 1) M N hM hN 0
  simp only [OMA.S_mo_352230.spectralMass, OMA.S_mo_352230.average, M, N, ZetaAux.rm] at key
  simp [Fin.sum_univ_succ, cM, cN] at key
  norm_num at key
