import OMAStatements.S_arxiv_2512_24483

namespace ZetaAux
open OMA.S_arxiv_2512_24483

theorem lprod_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℕ → Matrix ι ι ℝ) :
    ∀ s, (∀ r < s, ∀ i j, 0 ≤ A r i j) → ∀ i j, 0 ≤ lprod A s i j := by
  intro s
  induction s with
  | zero =>
    intro _ i j
    show 0 ≤ (1 : Matrix ι ι ℝ) i j
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  | succ s ih =>
    intro h i j
    have ih' := ih (fun r hr => h r (by omega))
    simp only [lprod, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h s (by omega) i k) (ih' k j)

theorem lprod_rowsum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℕ → Matrix ι ι ℝ) :
    ∀ s, (∀ r < s, ∀ i, ∑ j, A r i j = 1) → ∀ i, ∑ j, lprod A s i j = 1 := by
  intro s
  induction s with
  | zero =>
    intro _ i
    show ∑ j, (1 : Matrix ι ι ℝ) i j = 1
    simp [Matrix.one_apply]
  | succ s ih =>
    intro h i
    have ih' := ih (fun r hr => h r (by omega))
    simp only [lprod, Matrix.mul_apply]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ j, A s i k * lprod A s k j = A s i k := by
      intro k
      rw [← Finset.mul_sum, ih' k, mul_one]
    simp only [this]
    exact h s (by omega) i

theorem sub_sum_le {n : ℕ} (ℓ : Fin n) (f : Fin n → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k : {i : Fin n // i ≠ ℓ}, f k.1 ≤ ∑ k, f k := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun k => k ≠ ℓ)) (fun k => by simp) f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hf k)

theorem sub_sum_eq {n : ℕ} (ℓ : Fin n) (f : Fin n → ℝ) :
    ∑ k : {i : Fin n // i ≠ ℓ}, f k.1 = ∑ k, f k - f ℓ := by
  rw [← Finset.sum_subtype (Finset.univ.erase ℓ) (fun k => by simp) f,
    Finset.sum_erase_eq_sub (Finset.mem_univ ℓ)]

theorem part1 {n : ℕ} (ℓ : Fin n) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ∀ s : ℕ, (∀ r < s, ∀ i j, 0 ≤ A r i j) →
      ∀ i j, 0 ≤ lprod (fun r => del ℓ (A r)) s i j ∧
        lprod (fun r => del ℓ (A r)) s i j ≤ del ℓ (lprod A s) i j := by
  intro s
  induction s with
  | zero =>
    intro _ i j
    have e : lprod (fun r => del ℓ (A r)) 0 i j = del ℓ (lprod A 0) i j := by
      simp only [lprod, del, Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
    rw [e]
    refine ⟨?_, le_rfl⟩
    simp only [lprod, del, Matrix.submatrix_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ s ih =>
    intro h i j
    have ih' := ih (fun r hr => h r (by omega))
    have hP := lprod_nonneg A s (fun r hr => h r (by omega))
    have hL : ∀ k j, 0 ≤ lprod (fun r => del ℓ (A r)) s k j := fun k j => (ih' k j).1
    constructor
    · simp only [lprod, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (h s (by omega) i.1 k.1) (hL k j)
    · have e1 : lprod (fun r => del ℓ (A r)) (s + 1) i j =
          ∑ k : {i : Fin n // i ≠ ℓ}, A s i.1 k.1 * lprod (fun r => del ℓ (A r)) s k j := by
        simp only [lprod, Matrix.mul_apply, del, Matrix.submatrix_apply]
      have e2 : del ℓ (lprod A (s + 1)) i j =
          ∑ k : Fin n, A s i.1 k * lprod A s k j.1 := by
        simp only [lprod, Matrix.mul_apply, del, Matrix.submatrix_apply]
      rw [e1, e2]
      calc ∑ k : {i : Fin n // i ≠ ℓ}, A s i.1 k.1 * lprod (fun r => del ℓ (A r)) s k j
          ≤ ∑ k : {i : Fin n // i ≠ ℓ}, A s i.1 k.1 * lprod A s k.1 j.1 := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_left (ih' k j).2 (h s (by omega) i.1 k.1)
        _ ≤ ∑ k : Fin n, A s i.1 k * lprod A s k j.1 :=
            sub_sum_le ℓ (fun k => A s i.1 k * lprod A s k j.1)
              (fun k => mul_nonneg (h s (by omega) i.1 k) (hP k j.1))

end ZetaAux

open OMA.S_arxiv_2512_24483 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24483.main := by
  intro n ℓ A
  refine ⟨fun s h => ZetaAux.part1 ℓ A s h, ?_⟩
  intro B η hA hS hη i
  have h1 := ZetaAux.part1 ℓ A B hA
  have hrow := ZetaAux.lprod_rowsum A B hS i.1
  have key : ∑ j : {i : Fin n // i ≠ ℓ}, |lprod (fun r => del ℓ (A r)) B i j| ≤
      ∑ j : {i : Fin n // i ≠ ℓ}, lprod A B i.1 j.1 := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_of_nonneg (h1 i j).1]
    exact (h1 i j).2
  have e := ZetaAux.sub_sum_eq ℓ (fun k => lprod A B i.1 k)
  rw [hrow] at e
  have := hη i.1 ℓ
  linarith
