import OMAStatements.S_mo_337332

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_337332.main := by
  intro Ω _ μ _ n X a p c t hn hc ht hind hmeas hbin hmean ha S G m g
  -- the centred summands
  set κ : NNReal := (‖c‖₊ / 2) ^ 2 with hκ
  have hca : ∀ i, |c * a i| = |c| := by
    intro i
    rcases ha i with h | h <;> simp [h]
  have hZ : ∀ i, HasSubgaussianMGF (fun ω => c * a i * X i ω - ∫ ω', c * a i * X i ω' ∂μ) κ μ ∧
      Integrable (fun ω => c * a i * X i ω) μ := by
    intro i
    have hb : ∀ᵐ ω ∂μ, c * a i * X i ω ∈ Set.Icc (min 0 (c * a i)) (max 0 (c * a i)) := by
      filter_upwards [hbin i] with ω hω
      rcases hω with h | h
      · simp [h]
      · simp only [h, mul_one]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    have hm : AEMeasurable (fun ω => c * a i * X i ω) μ := ((hmeas i).const_mul _).aemeasurable
    refine ⟨?_, Integrable.of_mem_Icc _ _ hm hb⟩
    have := hasSubgaussianMGF_of_mem_Icc (μ := μ) hm hb
    have e : ‖max 0 (c * a i) - min 0 (c * a i)‖₊ = ‖c‖₊ := by
      have : max 0 (c * a i) - min 0 (c * a i) = |c * a i| := by
        rw [max_sub_min_eq_abs', zero_sub, abs_neg]  
      rw [this, hca i]
      exact NNReal.eq (by simp)
    rw [e] at this
    exact this
  have hY := fun i => (hZ i).1
  have hint := fun i => (hZ i).2
  have hmu : ∀ i, ∫ ω, c * a i * X i ω ∂μ = c * a i * p := by
    intro i
    rw [integral_const_mul, hmean i]
  have hsum_eq : ∀ ω, ∑ i, (c * a i * X i ω - ∫ ω', c * a i * X i ω' ∂μ) = S ω - m := by
    intro ω
    simp only [hmu, S, m, Finset.sum_sub_distrib]
  have hindY : iIndepFun (fun i ω => c * a i * X i ω - ∫ ω', c * a i * X i ω' ∂μ) μ := by
    have := hind.comp (fun i x => c * a i * x - ∫ ω', c * a i * X i ω' ∂μ)
      (fun i => (measurable_const.mul measurable_id).sub measurable_const)
    exact this
  have hsub := HasSubgaussianMGF.sum_of_iIndepFun hindY (s := Finset.univ)
    (c := fun _ => κ) (fun i _ => hY i)
  have hsub' : HasSubgaussianMGF (fun ω => S ω - m) (∑ i : Fin n, κ) μ :=
    hsub.congr (Filter.Eventually.of_forall hsum_eq)
  have hSint' : Integrable S μ := integrable_finsetSum _ fun i _ => hint i
  have hSint : Integrable (fun ω => S ω - m) μ := hsub'.integrable
  have hS : ∫ ω, S ω ∂μ = m := by
    show ∫ ω, ∑ i, c * a i * X i ω ∂μ = m
    rw [integral_finsetSum _ (fun i _ => hint i)]
    simp [hmu, m]
  have hS0 : ∫ ω, (S ω - m) ∂μ = 0 := by
    rw [integral_sub hSint' (integrable_const _), hS]; simp
  have hexp : Integrable (fun ω => Real.exp (S ω - m)) μ := by
    simpa using hsub'.integrable_exp_mul 1
  have h1 : (1 : ℝ) ≤ ∫ ω, Real.exp (S ω - m) ∂μ := by
    have hle : ∫ ω, (1 + (S ω - m)) ∂μ ≤ ∫ ω, Real.exp (S ω - m) ∂μ :=
      integral_mono ((integrable_const _).add hSint) hexp
        (fun ω => by linarith [Real.add_one_le_exp (S ω - m)])
    rw [integral_add (integrable_const _) hSint, hS0] at hle
    simpa using hle
  have hg : g = Real.exp m * ∫ ω, Real.exp (S ω - m) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    simp [G, ← Real.exp_add]
  have hge : Real.exp m ≤ g := by
    rw [hg]; nlinarith [Real.exp_pos m]
  have hpos : 0 < g + t := by linarith [Real.exp_pos m]
  have hε : 0 ≤ Real.log (g + t) - m := by
    have : m ≤ Real.log (g + t) := by
      rw [Real.le_log_iff_exp_le hpos]; linarith
    linarith
  have hmain := hsub'.measure_ge_le hε
  have hconst : (2 : ℝ) * ((∑ i : Fin n, κ : NNReal) : ℝ) = (n : ℝ) * c ^ 2 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hκ]
    push_cast
    rw [nsmul_eq_mul, Real.norm_eq_abs]
    have : |c| ^ 2 = c ^ 2 := sq_abs c
    nlinarith [this]
  calc μ.real {ω | t < G ω - g}
      ≤ μ.real {ω | Real.log (g + t) - m ≤ S ω - m} := by
        apply measureReal_mono _
        intro ω hω
        have hω' : g + t < Real.exp (S ω) := by simp only [Set.mem_setOf_eq, G] at hω; linarith
        have := (Real.log_lt_iff_lt_exp hpos).mpr hω'
        simp only [Set.mem_setOf_eq]
        linarith
    _ ≤ Real.exp (-(Real.log (g + t) - m) ^ 2 / (2 * ((∑ i : Fin n, κ : NNReal) : ℝ))) := hmain
    _ = _ := by rw [hconst]
