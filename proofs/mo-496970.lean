import OMAStatements.S_mo_496970

namespace ZetaAux496970
open MeasureTheory Complex OMA.S_mo_496970

lemma term_le_two (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ 2 := by
  have h1 : ‖charFun (μ : Measure ℝ) t‖ ≤ 1 := norm_charFun_le_one t
  have h2 : ‖charFun (ν : Measure ℝ) t‖ ≤ 1 := norm_charFun_le_one t
  have h3 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 2 := by
    calc _ ≤ ‖charFun (μ : Measure ℝ) t‖ + ‖charFun (ν : Measure ℝ) t‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have h4 : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma bdd (μ ν : ProbabilityMeasure ℝ) :
    BddAbove (Set.range fun t : ℝ =>
      ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) :=
  ⟨2, by rintro _ ⟨t, rfl⟩; exact term_le_two μ ν t⟩

lemma le_dist (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ fourierDist μ ν :=
  le_ciSup (bdd μ ν) t

lemma testbound_le (n : ℕ) (C : ℝ) (μ ν : ProbabilityMeasure ℝ) (hn : 0 < n)
    (hT : TestBound (C / n) μ ν) : fourierDist μ ν ≤ C / n := by
  apply ciSup_le
  intro t
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (↑t * z * Complex.I)) (Metric.ball 0 2) := by
    apply Differentiable.differentiableOn
    fun_prop
  have hbd : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖Complex.exp (↑t * z * Complex.I)‖ ≤ Real.exp (2 * |t|) := by
    intro z hz
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hz2 : ‖z‖ < 2 := by simpa using hz
    have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have : (↑t * z * Complex.I).re = -t * z.im := by simp
    rw [this]
    calc -t * z.im ≤ |(-t * z.im)| := le_abs_self _
      _ = |t| * |z.im| := by rw [abs_mul, abs_neg]
      _ ≤ |t| * 2 := by apply mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = 2 * |t| := by ring
  have key : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ C / n * Real.exp (2 * |t|) := by
    rw [charFun_apply_real, charFun_apply_real]
    exact hT (fun z => Complex.exp (↑t * z * Complex.I)) (Real.exp (2 * |t|)) hdiff hbd
  rw [div_le_iff₀ (Real.exp_pos _)]
  exact key

theorem sol :
    (∀ μ ν, 0 ≤ fourierDist μ ν) ∧
    (∀ μ ν, fourierDist μ ν = 0 ↔ μ = ν) ∧
    (∀ μ ν, fourierDist μ ν = fourierDist ν μ) ∧
    (∀ μ ν ξ, fourierDist μ ξ ≤ fourierDist μ ν + fourierDist ν ξ) ∧
    (∀ (n : ℕ) (C : ℝ) (μ ν : ProbabilityMeasure ℝ), 0 < n → 0 ≤ C →
      (μ : Measure ℝ) (Set.Icc 0 1) = 1 → (ν : Measure ℝ) (Set.Icc 0 1) = 1 →
      TestBound (C / n) μ ν → fourierDist μ ν ≤ C / n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    exact Real.iSup_nonneg fun t => div_nonneg (norm_nonneg _) (Real.exp_pos _).le
  · intro μ ν
    constructor
    · intro h
      have hz : ∀ t, charFun (μ : Measure ℝ) t = charFun (ν : Measure ℝ) t := by
        intro t
        have h1 := le_dist μ ν t
        rw [h] at h1
        have h2 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 0 := by
          by_contra hc
          push_neg at hc
          have := div_pos hc (Real.exp_pos (2 * |t|))
          linarith
        have h3 := norm_le_zero_iff.mp h2
        exact sub_eq_zero.mp h3
      have : (μ : Measure ℝ) = (ν : Measure ℝ) := Measure.ext_of_charFun (funext hz)
      exact Subtype.ext this
    · intro h
      subst h
      simp [fourierDist]
  · intro μ ν
    unfold fourierDist
    congr 1
    funext t
    rw [norm_sub_rev]
  · intro μ ν ξ
    apply ciSup_le
    intro t
    have h1 : ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ ≤
        ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ +
        ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ := by
      calc _ = ‖(charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t) +
            (charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have h2 := le_dist μ ν t
    have h3 := le_dist ν ξ t
    have hE := Real.exp_pos (2 * |t|)
    calc _ ≤ (‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ +
        ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖) / Real.exp (2 * |t|) :=
          div_le_div_of_nonneg_right h1 hE.le
      _ = _ := add_div _ _ _
      _ ≤ _ := add_le_add h2 h3
  · intro n C μ ν hn _ _ _ hT
    exact testbound_le n C μ ν hn hT

end ZetaAux496970

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := ZetaAux496970.sol
