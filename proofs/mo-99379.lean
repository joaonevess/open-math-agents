import OMAStatements.S_mo_99379


namespace ZA99379
open OMA.S_mo_99379 Finset

lemma rf_zero (x : ℂ) : risingFactorial x 0 = 1 := by simp [risingFactorial]

lemma rf_succ (x : ℂ) (n : ℕ) :
    risingFactorial x (n + 1) = risingFactorial x n * (x + n) := by
  unfold risingFactorial
  rw [Fin.prod_univ_castSucc]
  simp

lemma rf_one_eq (k : ℕ) : risingFactorial 1 k = (k.factorial : ℂ) := by
  induction k with
  | zero => simp [rf_zero]
  | succ k ih => rw [rf_succ, ih, Nat.factorial_succ]; push_cast; ring

lemma rf_two_eq (k : ℕ) : risingFactorial 2 k = ((k + 1).factorial : ℂ) := by
  induction k with
  | zero => simp [rf_zero]
  | succ k ih => rw [rf_succ, ih, Nat.factorial_succ (k + 1)]; push_cast; ring

lemma rf_neg_one_ge2 (k : ℕ) : risingFactorial (-1) (k + 2) = 0 := by
  unfold risingFactorial
  apply Finset.prod_eq_zero (i := ⟨1, by omega⟩) (mem_univ _)
  simp

lemma g1 (k : ℕ) : gaussianCoeff 1 1 1 1 k = 1 := by
  unfold gaussianCoeff
  rw [rf_one_eq, one_pow]
  have : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

lemma g2_zero : gaussianCoeff (-1) 1 2 1 0 = 1 := by
  simp [gaussianCoeff, rf_zero]

lemma g2_one : gaussianCoeff (-1) 1 2 1 1 = -(2 : ℂ)⁻¹ := by
  rw [gaussianCoeff, rf_succ, rf_zero, rf_one_eq, rf_two_eq]
  norm_num

lemma g2_add2 (k : ℕ) : gaussianCoeff (-1) 1 2 1 (k + 2) = 0 := by
  rw [gaussianCoeff, rf_neg_one_ge2]
  simp

lemma g2_sum (m : ℕ) : ∑ j ∈ range (m + 2), gaussianCoeff (-1) 1 2 1 j = (2 : ℂ)⁻¹ := by
  induction m with
  | zero => simp [Finset.sum_range_succ, g2_zero, g2_one]; ring
  | succ m ih => rw [Finset.sum_range_succ, ih, g2_add2]; ring

lemma pc_formula (n : ℕ) : productExampleCoeff n = if n = 0 then 1 else (2 : ℂ)⁻¹ := by
  unfold productExampleCoeff
  simp only [g1, one_mul]
  have h := Finset.sum_range_reflect (fun j => gaussianCoeff (-1) 1 2 1 j) (n + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  rcases n with _ | m
  · simp [g2_zero]
  · simpa using g2_sum m

lemma rf_prod_succ {p : ℕ} (a : Fin p → ℂ) (n : ℕ) :
    ∏ i, risingFactorial (a i) (n + 1) = (∏ i, risingFactorial (a i) n) * ∏ i, (a i + n) := by
  simp only [rf_succ]
  rw [Finset.prod_mul_distrib]

end ZA99379

open ZA99379 OMA.S_mo_99379 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_99379.main := by
  refine ⟨pc_formula, ?_⟩
  rintro ⟨p, q, a, b, w, h⟩
  have hc : ∀ n : ℕ, 1 ≤ n →
      (∏ i, risingFactorial (a i) n) * w ^ n =
        (2 : ℂ)⁻¹ * ((∏ j, risingFactorial (b j) n) * (n.factorial : ℂ)) ∧
      (∏ j, risingFactorial (b j) n) * (n.factorial : ℂ) ≠ 0 := by
    intro n hn
    have h1 := h n
    rw [pc_formula, if_neg (by omega)] at h1
    unfold hypergeometricCoeff at h1
    have hD : (∏ j, risingFactorial (b j) n) * (n.factorial : ℂ) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h1
      exact (inv_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)) h1.symm
    refine ⟨?_, hD⟩
    rw [div_eq_iff hD] at h1
    exact h1
  -- recurrence for n ≥ 1
  have hrec : ∀ n : ℕ, 1 ≤ n →
      w * ∏ i, (a i + (n : ℂ)) = ((n : ℂ) + 1) * ∏ j, (b j + (n : ℂ)) := by
    intro n hn
    obtain ⟨e1, hD⟩ := hc n hn
    obtain ⟨e2, _⟩ := hc (n + 1) (by omega)
    rw [rf_prod_succ, rf_prod_succ, Nat.factorial_succ, pow_succ] at e2
    push_cast at e2
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hB : (∏ j, risingFactorial (b j) n) ≠ 0 := by
      intro h0; apply hD; simp [h0]
    -- cancel
    have : ((∏ j, risingFactorial (b j) n) * (n.factorial : ℂ)) *
        (w * ∏ i, (a i + (n : ℂ))) =
        ((∏ j, risingFactorial (b j) n) * (n.factorial : ℂ)) *
        (((n : ℂ) + 1) * ∏ j, (b j + (n : ℂ))) := by
      have e3 : (∏ i, risingFactorial (a i) n) * w ^ n * (w * ∏ i, (a i + (n : ℂ))) =
          (2 : ℂ)⁻¹ * ((∏ j, risingFactorial (b j) n) * (n.factorial : ℂ)) *
          (w * ∏ i, (a i + (n : ℂ))) := by rw [e1]
      calc ((∏ j, risingFactorial (b j) n) * (n.factorial : ℂ)) *
            (w * ∏ i, (a i + (n : ℂ)))
          = 2 * ((∏ i, risingFactorial (a i) n) * w ^ n * (w * ∏ i, (a i + (n : ℂ)))) := by
            rw [e3]; ring
        _ = 2 * ((∏ i, risingFactorial (a i) n) * (∏ i, (a i + (n : ℂ))) * (w ^ n * w)) := by ring
        _ = 2 * ((2 : ℂ)⁻¹ * ((∏ j, risingFactorial (b j) n) * ∏ j, (b j + (n : ℂ))) *
              (((n : ℂ) + 1) * (n.factorial : ℂ))) := by rw [e2]; ring
        _ = _ := by ring
    exact mul_left_cancel₀ hD this
  -- polynomial identity
  have hpoly : (Polynomial.C w * ∏ i, (Polynomial.X + Polynomial.C (a i)) -
      (Polynomial.X + 1) * ∏ j, (Polynomial.X + Polynomial.C (b j)) : Polynomial ℂ) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ))
    · intro x y hxy
      have := Nat.cast_injective (R := ℂ) hxy
      omega
    · intro n
      show Polynomial.eval _ _ = 0
      have := hrec (n + 1) (by omega)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have e1' : ∏ x, (((n + 1 : ℕ) : ℂ) + a x) = ∏ x, (a x + ((n + 1 : ℕ) : ℂ)) :=
        Finset.prod_congr rfl (fun _ _ => add_comm _ _)
      have e2' : ∏ x, (((n + 1 : ℕ) : ℂ) + b x) = ∏ x, (b x + ((n + 1 : ℕ) : ℂ)) :=
        Finset.prod_congr rfl (fun _ _ => add_comm _ _)
      rw [e1', e2']
      linear_combination this
  obtain ⟨e1, hD⟩ := hc 1 le_rfl
  have hr1 : ∀ x : ℂ, risingFactorial x 1 = x := by
    intro x; rw [rf_succ, rf_zero]; simp
  simp only [hr1, Nat.factorial_one, pow_one, Nat.cast_one, mul_one] at e1 hD
  have h0 : w * ∏ i, a i = ∏ j, b j := by
    have := congrArg (Polynomial.eval (0 : ℂ)) hpoly
    simpa [sub_eq_zero, Polynomial.eval_prod] using this
  apply hD
  linear_combination (-2) * h0 + 2 * e1
