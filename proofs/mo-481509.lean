import OMAStatements.S_mo_481509

namespace ZetaAux

noncomputable def sg (w : ℝ) : ℝ := if 0 ≤ w then 1 else -1

theorem sg_mul_abs (w : ℝ) : sg w * |w| = w := by
  unfold sg
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.1 h)]; ring

noncomputable def alpha {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) : ℝ :=
  Real.sqrt (|W a b| / 4)

theorem alpha_sq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    alpha W a b * alpha W a b = |W a b| / 4 :=
  Real.mul_self_sqrt (by positivity)

noncomputable def mu {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (p : Fin n × Fin n) : ℝ :=
  if i = p.1 then alpha W p.1 p.2 else if i = p.2 then sg (W p.1 p.2) * alpha W p.1 p.2 else 0

theorem gram {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j, W i j = W j i)
    {i j : Fin n} (hij : i ≠ j) :
    ∑ p : Fin n × Fin n, mu W i p * mu W j p = W i j / 2 := by
  rw [Fintype.sum_eq_add (i, j) (j, i) (by simp [hij]) ?_]
  · have h1 : mu W i (i, j) * mu W j (i, j) = sg (W i j) * (alpha W i j * alpha W i j) := by
      simp only [mu, if_true, if_neg hij.symm]; ring
    have h2 : mu W i (j, i) * mu W j (j, i) = sg (W j i) * (alpha W j i * alpha W j i) := by
      simp only [mu, if_true, if_neg hij]; ring
    rw [h1, h2, alpha_sq, alpha_sq, hs j i]
    have := sg_mul_abs (W i j)
    linarith
  · rintro ⟨a, b⟩ ⟨h1, h2⟩
    simp only [mu]
    split_ifs <;> simp_all

theorem sumsq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) - (if j = k then (1 : ℝ) else 0)) ^ 2 = 2 := by
  rw [Fintype.sum_eq_add i j hij ?_]
  · simp [hij, hij.symm]; norm_num
  · intro k ⟨h1, h2⟩
    simp [Ne.symm h1, Ne.symm h2]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_481509.main := by
  intro n W hs hd
  refine ⟨n * n, n, fun i k => ZetaAux.mu W i (finProdFinEquiv.symm k),
    fun i k => if i = k then 1 else 0, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [hd]
  · have hx : ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) - (if j = k then (1 : ℝ) else 0)) ^ 2 = 2 :=
      ZetaAux.sumsq hij
    have hm : ∑ k : Fin (n * n), ZetaAux.mu W i (finProdFinEquiv.symm k) *
        ZetaAux.mu W j (finProdFinEquiv.symm k) = W i j / 2 := by
      rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => ZetaAux.mu W i p * ZetaAux.mu W j p)]
      exact ZetaAux.gram W hs hij
    rw [hm, hx]; ring
