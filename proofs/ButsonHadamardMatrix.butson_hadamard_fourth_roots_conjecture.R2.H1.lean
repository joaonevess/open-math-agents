import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2

namespace A5BH

open Complex

lemma unit_of_pow4 {z : ℂ} (h : z ^ 4 = 1) : z * star z = 1 := by
  have hn : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 4 = 1 := by rw [← norm_pow, h, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h1
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  norm_num

/-- The doubly bordered array: rows and columns indexed by a half (`Bool`) and a border
position (`none`) or a sequence position (`some j`). -/
noncomputable def bord {l : ℕ} (a b : Fin l → ℂ) :
    Bool × Option (Fin l) → Bool × Option (Fin l) → ℂ
  | (true, none), (true, none) => 1
  | (true, none), (false, none) => I
  | (true, none), (true, some _) => I
  | (true, none), (false, some _) => -I
  | (false, none), (true, none) => 1
  | (false, none), (false, none) => -I
  | (false, none), (true, some _) => -1
  | (false, none), (false, some _) => -1
  | (true, some _), (true, none) => 1
  | (true, some _), (false, none) => 1
  | (true, some i), (true, some j) => a (j + i)
  | (true, some i), (false, some j) => b (j + i)
  | (false, some _), (true, none) => 1
  | (false, some _), (false, none) => -1
  | (false, some i), (true, some j) => star (b (-(j + i)))
  | (false, some i), (false, some j) => -star (a (-(j + i)))

lemma sum_split {l : ℕ} (f : Bool × Option (Fin l) → ℂ) :
    ∑ t, f t = f (true, none) + f (false, none) + ∑ j, f (true, some j) +
      ∑ j, f (false, some j) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option, Fintype.sum_option]
  ring

set_option maxHeartbeats 2000000 in
theorem construct (l : ℕ) (hl : 0 < l) (a b : Fin l → ℂ)
    (roots : ∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1)
    (hsa : ∑ j, a j = 0) (hsb : ∑ j, b j = 1 + I)
    (hpaf : ∀ i k : Fin l, i ≠ k →
      (∑ j : Fin l, (a (j + i) * star (a (j + k)) + b (j + i) * star (b (j + k)))) = -2) :
    ∃ M, ButsonHadamardMatrix.IsButsonHadamard (n := 2 * (l + 1)) 4 M := by
  classical
  haveI : NeZero l := ⟨by omega⟩
  have sI : star (I : ℂ) = -I := Complex.conj_I
  have ua : ∀ j, a j * star (a j) = 1 := fun j => unit_of_pow4 (roots j).1
  have ub : ∀ j, b j * star (b j) = 1 := fun j => unit_of_pow4 (roots j).2
  have ua' : ∀ j, star (a j) * a j = 1 := fun j => by rw [mul_comm]; exact ua j
  have ub' : ∀ j, star (b j) * b j = 1 := fun j => by rw [mul_comm]; exact ub j
  have rA : ∀ i, ∑ j, a (j + i) = 0 := fun i => (Equiv.sum_comp (Equiv.addRight i) a).trans hsa
  have rB : ∀ i, ∑ j, b (j + i) = 1 + I := fun i => (Equiv.sum_comp (Equiv.addRight i) b).trans hsb
  have nA : ∀ i, ∑ j, a (-(j + i)) = 0 := fun i =>
    (Equiv.sum_comp ((Equiv.addRight i).trans (Equiv.neg (Fin l))) a).trans hsa
  have nB : ∀ i, ∑ j, b (-(j + i)) = 1 + I := fun i =>
    (Equiv.sum_comp ((Equiv.addRight i).trans (Equiv.neg (Fin l))) b).trans hsb
  have sA : ∀ i, ∑ j, star (a (j + i)) = 0 := fun i => by rw [← star_sum, rA, star_zero]
  have sB : ∀ i, ∑ j, star (b (j + i)) = 1 - I := fun i => by
    rw [← star_sum, rB, star_add, star_one, sI, sub_eq_add_neg]
  have snA : ∀ i, ∑ j, star (a (-(j + i))) = 0 := fun i => by rw [← star_sum, nA, star_zero]
  have snB : ∀ i, ∑ j, star (b (-(j + i))) = 1 - I := fun i => by
    rw [← star_sum, nB, star_add, star_one, sI, sub_eq_add_neg]
  have hcard : ∀ c : ℂ, ∑ _j : Fin l, c = (l : ℂ) * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have S1 : ∀ i k, ∑ j, a (j + i) * star (a (j + k)) + ∑ j, b (j + i) * star (b (j + k)) =
      if i = k then 2 * (l : ℂ) else -2 := by
    intro i k
    rw [← Finset.sum_add_distrib]
    by_cases h : i = k
    · subst h
      rw [if_pos rfl]
      simp only [ua, ub]
      rw [hcard]
      ring
    · rw [if_neg h]
      exact hpaf i k h
  have S4 : ∀ i k, ∑ j, a (j + i) * b (-(j + k)) = ∑ j, b (j + i) * a (-(j + k)) := by
    intro i k
    refine Fintype.sum_equiv ((Equiv.addRight (i + k)).trans (Equiv.neg (Fin l))) _ _
      (fun j => ?_)
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply]
    have e1 : -(j + (i + k)) + i = -(j + k) := by abel
    have e2 : -(-(j + (i + k)) + k) = j + i := by abel
    rw [e1, e2, mul_comm]
  have S4' : ∀ i k, ∑ j, star (b (-(j + i))) * star (a (j + k)) =
      ∑ j, star (a (-(j + i))) * star (b (j + k)) := by
    intro i k
    have h := congrArg star (S4 k i)
    simpa only [star_sum, star_mul] using h
  have S5 : ∀ i k, ∑ j, star (b (-(j + i))) * b (-(j + k)) +
      ∑ j, star (a (-(j + i))) * a (-(j + k)) = if i = k then 2 * (l : ℂ) else -2 := by
    intro i k
    by_cases h : i = k
    · subst h
      rw [if_pos rfl]
      simp only [ua', ub']
      rw [hcard]
      ring
    · rw [if_neg h]
      have hp := hpaf (-k) (-i) (fun h' => h (neg_injective h').symm)
      rw [← Finset.sum_add_distrib, ← hp]
      refine Fintype.sum_equiv (Equiv.neg (Fin l)) _ _ (fun j => ?_)
      simp only [Equiv.neg_apply]
      have e1 : -j + -k = -(j + k) := by abel
      have e2 : -j + -i = -(j + i) := by abel
      rw [e1, e2]
      ring
  have gram : ∀ x y, ∑ t, bord a b x t * star (bord a b y t) =
      if x = y then ((2 * (l + 1) : ℕ) : ℂ) else 0 := by
    intro x y
    rw [sum_split]
    rcases x with ⟨_ | _, _ | i⟩ <;> rcases y with ⟨_ | _, _ | k⟩ <;>
      simp only [bord, star_one, star_neg, star_star, sI, mul_one, one_mul, mul_neg, neg_mul,
        neg_neg, Finset.sum_neg_distrib, Prod.mk.injEq, Option.some.injEq, true_and,
        reduceCtorEq, and_false, false_and, if_false, Bool.false_eq_true, Bool.true_eq_false,
        and_true, if_true]
    -- 1: R2 R2
    · try simp only [hcard]
      push_cast
      linear_combination (-1 : ℂ) * Complex.I_sq
    -- 2: R2 B4
    · rw [nB, nA]
      ring
    -- 3: R2 R1
    · try simp only [hcard]
      linear_combination Complex.I_sq
    -- 4: R2 B3
    · rw [sA, sB]
      ring
    -- 5: B4 R2
    · rw [snB, snA]
      ring
    -- 6: B4 B4
    · rw [add_assoc, S5]
      split_ifs <;> push_cast <;> ring
    -- 7: B4 R1
    · rw [← Finset.sum_mul, ← Finset.sum_mul, snB, snA]
      linear_combination Complex.I_sq
    -- 8: B4 B3
    · rw [S4']
      ring
    -- 9: R1 R2
    · try simp only [hcard]
      linear_combination Complex.I_sq
    -- 10: R1 B4
    · rw [← Finset.mul_sum, ← Finset.mul_sum, nB, nA]
      linear_combination Complex.I_sq
    -- 11: R1 R1
    · try simp only [hcard]
      push_cast
      linear_combination (-(1 + 2 * (l : ℂ))) * Complex.I_sq
    -- 12: R1 B3
    · rw [← Finset.mul_sum, ← Finset.mul_sum, sA, sB]
      linear_combination Complex.I_sq
    -- 13: B3 R2
    · rw [rA, rB]
      ring
    -- 14: B3 B4
    · rw [S4]
      ring
    -- 15: B3 R1
    · rw [← Finset.sum_mul, ← Finset.sum_mul, rA, rB]
      linear_combination Complex.I_sq
    -- 16: B3 B3
    · rw [add_assoc, S1]
      split_ifs <;> push_cast <;> ring
  have hm4 : ∀ z : ℂ, z ^ 4 = 1 → (-z) ^ 4 = 1 := fun z hz => by
    rw [neg_pow, hz]
    norm_num
  have hs4 : ∀ z : ℂ, z ^ 4 = 1 → (star z) ^ 4 = 1 := fun z hz => by
    rw [← star_pow, hz, star_one]
  have hpow : ∀ x y, bord a b x y ^ 4 = 1 := by
    intro x y
    rcases x with ⟨_ | _, _ | i⟩ <;> rcases y with ⟨_ | _, _ | k⟩ <;> simp only [bord]
    · exact hm4 _ Complex.I_pow_four
    · exact hm4 _ (one_pow 4)
    · exact one_pow 4
    · exact hm4 _ (one_pow 4)
    · exact hm4 _ (one_pow 4)
    · exact hm4 _ (hs4 _ (roots _).1)
    · exact one_pow 4
    · exact hs4 _ (roots _).2
    · exact Complex.I_pow_four
    · exact hm4 _ Complex.I_pow_four
    · exact one_pow 4
    · exact Complex.I_pow_four
    · exact one_pow 4
    · exact (roots _).2
    · exact one_pow 4
    · exact (roots _).1
  let e : Fin (2 * (l + 1)) ≃ (Bool × Option (Fin l)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, Fintype.card_option])
  refine ⟨Matrix.submatrix (bord a b) e e, by norm_num, fun i j => hpow (e i) (e j), ?_⟩
  ext i j
  change (∑ t, bord a b (e i) (e t) * star (bord a b (e j) (e t))) = _
  rw [e.sum_comp (fun t => bord a b (e i) t * star (bord a b (e j) t)), gram]
  simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite]

end A5BH

theorem OMA.solution :
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2.H1 := by
  intro l hl a b roots hsa hsb hpaf
  exact A5BH.construct l hl a b roots hsa hsb hpaf
