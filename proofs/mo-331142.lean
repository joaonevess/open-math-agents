import OMAStatements.S_mo_331142

namespace ZetaAux
open OMA.S_mo_331142 Matrix
open scoped MatrixGroups

lemma block_mul {k : Type} [Field k] (A B : SL(2, k)) : block (A * B) = block A * block B := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

lemma block_one {k : Type} [Field k] : block (1 : SL(2, k)) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

lemma root_add {k : Type} [Field k] (x y : k) : root (x + y) = root x * root y := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [root, Matrix.mul_apply, Fin.sum_univ_three, add_comm]

lemma root_zero {k : Type} [Field k] : root (0 : k) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [root]

def blockHom (k : Type) [Field k] : SL(2, k) →* SL(3, k) where
  toFun := block
  map_one' := block_one
  map_mul' := block_mul

def rootHom (k : Type) [Field k] : Multiplicative k →* SL(3, k) where
  toFun x := root (Multiplicative.toAdd x)
  map_one' := root_zero
  map_mul' x y := root_add _ _

def unip {k : Type} [Field k] (x : k) : SL(2, k) := ⟨!![1, x; 0, 1], by simp⟩

lemma block_unip {k : Type} [Field k] (x : k) : block (unip x) = root x := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, unip, root]

lemma conj_unip {k : Type} [Field k] (x : k) :
    upper k * block (unip x) * (upper k)⁻¹ = root x := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, unip, root, upper, Matrix.mul_apply, Fin.sum_univ_three]

lemma entries {k : Type} [Field k] (A B : SL(2, k)) (h : upper k * block B = block A * upper k) :
    block A = root (A 0 1) := by
  have h' := congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k)) h
  simp only [Matrix.SpecialLinearGroup.coe_mul] at h'
  have e01 := congrFun (congrFun h' 0) 1
  have e21 := congrFun (congrFun h' 2) 1
  have e22 := congrFun (congrFun h' 2) 2
  have e12 := congrFun (congrFun h' 1) 2
  simp [block, upper, Matrix.mul_apply, Fin.sum_univ_three] at e01 e21 e22 e12
  have a00 : (A : Matrix (Fin 2) (Fin 2) k) 0 0 = 1 := e01.symm
  have a10 : (A : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := e21.symm
  have a11 : (A : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := e22.symm.trans e12
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, root, a00, a10, a11]

end ZetaAux

open scoped MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_331142.main := by
  intro k _ _
  refine ⟨ZetaAux.blockHom k, ZetaAux.rootHom k, fun A => rfl, fun x => rfl, ?_, ?_, ?_⟩
  · intro A B h
    have h' : (A : Matrix (Fin 2) (Fin 2) k) = B := by
      have := congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k)) h
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [ZetaAux.blockHom, OMA.S_mo_331142.block] using congrFun (congrFun this 0) 0
      · simpa [ZetaAux.blockHom, OMA.S_mo_331142.block] using congrFun (congrFun this 0) 2
      · simpa [ZetaAux.blockHom, OMA.S_mo_331142.block] using congrFun (congrFun this 2) 0
      · simpa [ZetaAux.blockHom, OMA.S_mo_331142.block] using congrFun (congrFun this 2) 2
    exact Subtype.ext h'
  · intro x y h
    have h0 := congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k) 0 2) h
    have hx : ((ZetaAux.rootHom k x : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) 0 2 =
        Multiplicative.toAdd x := by
      show ((OMA.S_mo_331142.root (Multiplicative.toAdd x) : SL(3, k)) :
        Matrix (Fin 3) (Fin 3) k) 0 2 = _
      simp [OMA.S_mo_331142.root]
    have hy : ((ZetaAux.rootHom k y : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) 0 2 =
        Multiplicative.toAdd y := by
      show ((OMA.S_mo_331142.root (Multiplicative.toAdd y) : SL(3, k)) :
        Matrix (Fin 3) (Fin 3) k) 0 2 = _
      simp [OMA.S_mo_331142.root]
    simp only [hx, hy] at h0
    exact h0
  · intro M
    constructor
    · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
      have hA' : OMA.S_mo_331142.block A = M := hA
      have h1 : OMA.S_mo_331142.upper k * OMA.S_mo_331142.block B = M * OMA.S_mo_331142.upper k := by
        rw [← hB]; simp [ZetaAux.blockHom]
      refine ⟨Multiplicative.ofAdd (A 0 1), ?_⟩
      show OMA.S_mo_331142.root (A 0 1) = M
      rw [← hA']
      exact (ZetaAux.entries A B (by rw [hA']; exact h1)).symm
    · rintro ⟨x, hx⟩
      have hx' : OMA.S_mo_331142.root (Multiplicative.toAdd x) = M := hx
      refine ⟨⟨ZetaAux.unip (Multiplicative.toAdd x), ?_⟩, ⟨ZetaAux.unip (Multiplicative.toAdd x), ?_⟩⟩
      · show OMA.S_mo_331142.block _ = M
        rw [ZetaAux.block_unip, hx']
      · show OMA.S_mo_331142.upper k * OMA.S_mo_331142.block _ * (OMA.S_mo_331142.upper k)⁻¹ = M
        rw [ZetaAux.conj_unip, hx']
