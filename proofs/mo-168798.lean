import OMAStatements.S_mo_168798

namespace ZetaAux

open Polynomial OMA.S_mo_168798

lemma natDegree_L {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (k : Fin n) :
    (L x k).natDegree < n := by
  unfold L
  have h1 := natDegree_C_mul_le ((Finset.prod (Finset.univ.erase k) (fun m => x k - x m))⁻¹)
    (∏ m ∈ Finset.univ.erase k, (X - C (x m)))
  rw [natDegree_finsetProd_X_sub_C_eq_card] at h1
  have h2 : (Finset.univ.erase k).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have := k.isLt
  omega

lemma eval_L {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (hx : Function.Injective x)
    (i k : Fin n) : (L x k).eval (x i) = if i = k then 1 else 0 := by
  unfold L
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  split_ifs with h
  · subst h
    rw [inv_mul_cancel₀]
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    have hm' : i ≠ m := fun e => (Finset.mem_erase.1 hm).1 e.symm
    exact sub_ne_zero.2 (fun e => hm' (hx e))
  · have hz : ∏ m ∈ Finset.univ.erase k, (x i - x m) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩) (sub_self _)
    rw [hz, mul_zero]

end ZetaAux

open OMA.S_mo_168798 in
theorem OMA.solution : type_of% @OMA.S_mo_168798.main := by
  intro K _ n x hx
  have h1 : V x * Minv x = 1 := by
    ext i k
    simp only [Matrix.mul_apply, V, Minv, Matrix.one_apply]
    have h := Polynomial.eval_eq_sum_range' (ZetaAux.natDegree_L x k) (x i)
    rw [ZetaAux.eval_L x hx] at h
    rw [← Fin.sum_univ_eq_sum_range (fun j => (L x k).coeff j * x i ^ j) n] at h
    rw [h]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  exact ⟨h1, mul_eq_one_comm.1 h1⟩
