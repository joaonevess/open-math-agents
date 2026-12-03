import OMAStatements.S_arxiv_2505_22556

namespace ZetaAux

open OMA.S_arxiv_2505_22556

theorem sum_sq_sub {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∑ i, (a i - b i) * (a i - b i) =
      ∑ i, a i * a i - 2 * ∑ i, a i * b i + ∑ i, b i * b i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem sum_sq_smul {ι : Type*} [Fintype ι] (c d : ℝ) (a b : ι → ℝ) :
    ∑ i, (c * a i) * (d * b i) = c * d * ∑ i, a i * b i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem form_smul_smul {p q : ℕ} (c d : ℝ) (x y : (Fin p → ℝ) × (Fin q → ℝ)) :
    form (c • x) (d • y) = c * d * form x y := by
  unfold form
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rw [sum_sq_smul, sum_sq_smul, mul_sub]

theorem Q_smul {p q : ℕ} (c : ℝ) (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    Q (c • x) = c ^ 2 * Q x := by
  unfold Q
  rw [form_smul_smul]
  ring

theorem Q_sub {p q : ℕ} (x y : (Fin p → ℝ) × (Fin q → ℝ)) :
    Q (x - y) = Q x - 2 * form x y + Q y := by
  unfold Q form
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  rw [sum_sq_sub, sum_sq_sub]
  ring

theorem form_comm {p q : ℕ} (x y : (Fin p → ℝ) × (Fin q → ℝ)) : form x y = form y x := by
  unfold form
  simp only [mul_comm]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_22556.main := by
  intro p q O hO x y hx hy
  have hQ1 : OMA.S_arxiv_2505_22556.Q (OMA.S_arxiv_2505_22556.inversion O x) =
      (OMA.S_arxiv_2505_22556.Q x)⁻¹ := by
    unfold OMA.S_arxiv_2505_22556.inversion
    rw [ZetaAux.Q_smul, hO]
    field_simp
  have hQ2 : OMA.S_arxiv_2505_22556.Q (OMA.S_arxiv_2505_22556.inversion O x -
      OMA.S_arxiv_2505_22556.inversion O y) =
      OMA.S_arxiv_2505_22556.Q (x - y) /
        (OMA.S_arxiv_2505_22556.Q x * OMA.S_arxiv_2505_22556.Q y) := by
    unfold OMA.S_arxiv_2505_22556.inversion
    rw [← map_smul, ← map_smul, ← map_sub, hO, ZetaAux.Q_sub, ZetaAux.Q_sub,
      ZetaAux.Q_smul, ZetaAux.Q_smul, ZetaAux.form_smul_smul]
    field_simp
    ring
  refine ⟨hQ1, ?_, ?_⟩
  · rw [hQ2]
    field_simp
  · intro h1 h2 h3
    rw [hQ2, abs_div, abs_mul]
    have hpos : 0 < |OMA.S_arxiv_2505_22556.Q x| * |OMA.S_arxiv_2505_22556.Q y| :=
      mul_pos (abs_pos.2 hx) (abs_pos.2 hy)
    have hlt : |OMA.S_arxiv_2505_22556.Q x| * |OMA.S_arxiv_2505_22556.Q y| < 1 := by
      calc |OMA.S_arxiv_2505_22556.Q x| * |OMA.S_arxiv_2505_22556.Q y|
          < 1 * 1 := mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
        _ = 1 := by norm_num
    have habs : 0 < |OMA.S_arxiv_2505_22556.Q (x - y)| := abs_pos.2 h3
    rw [lt_div_iff₀ hpos]
    nlinarith
